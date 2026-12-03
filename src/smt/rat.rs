use std::cmp::Ordering;
use std::ops::Neg;

/// An arithmetic result did not fit in `i128`; the solver reports "unknown" instead of guessing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Overflow;

/// Exact rational number backed by `i128` with `den > 0` and `gcd(|num|, den) == 1`.
/// Neither part is ever `i128::MIN`, so `abs` and negation can never overflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rat {
    pub num: i128,
    pub den: i128,
}

/// Greatest common divisor of two values that are not `i128::MIN`.
fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    if a == 1 || b == 1 {
        return 1;
    }
    // Native 64-bit remainders are far cheaper than 128-bit ones.
    if let (Ok(mut x), Ok(mut y)) = (u64::try_from(a), u64::try_from(b)) {
        while y != 0 {
            let t = x % y;
            x = y;
            y = t;
        }
        return if x == 0 { 1 } else { x as i128 };
    }
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

impl Rat {
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    pub const ONE: Rat = Rat { num: 1, den: 1 };

    pub fn new(mut num: i128, mut den: i128) -> Result<Self, Overflow> {
        debug_assert!(den != 0);
        if num == i128::MIN || den == i128::MIN {
            return Err(Overflow);
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        if den < 0 {
            num = -num;
            den = -den;
        }
        if den == 1 {
            return Ok(Self { num, den });
        }
        let g = gcd(num, den);
        Ok(Self { num: num / g, den: den / g })
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_pos(self) -> bool {
        self.num > 0
    }

    pub fn is_neg(self) -> bool {
        self.num < 0
    }

    pub fn is_int(self) -> bool {
        self.den == 1
    }

    pub fn floor(self) -> i128 {
        self.num.div_euclid(self.den)
    }

    pub fn checked_add(self, rhs: Rat) -> Result<Rat, Overflow> {
        if self.den == 1 && rhs.den == 1 {
            return Rat::new(self.num.checked_add(rhs.num).ok_or(Overflow)?, 1);
        }
        if self.den == rhs.den {
            return Rat::new(self.num.checked_add(rhs.num).ok_or(Overflow)?, self.den);
        }
        let g = gcd(self.den, rhs.den);
        let left = self.num.checked_mul(rhs.den / g).ok_or(Overflow)?;
        let right = rhs.num.checked_mul(self.den / g).ok_or(Overflow)?;
        let num = left.checked_add(right).ok_or(Overflow)?;
        let den = (self.den / g).checked_mul(rhs.den).ok_or(Overflow)?;
        Rat::new(num, den)
    }

    pub fn checked_sub(self, rhs: Rat) -> Result<Rat, Overflow> {
        self.checked_add(-rhs)
    }

    pub fn checked_mul(self, rhs: Rat) -> Result<Rat, Overflow> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Rat::ZERO);
        }
        if self.den == 1 && rhs.den == 1 {
            let num = self.num.checked_mul(rhs.num).ok_or(Overflow)?;
            return if num == i128::MIN { Err(Overflow) } else { Ok(Rat { num, den: 1 }) };
        }
        // Cross-reduce first so the products stay as small as possible.
        let g1 = gcd(self.num, rhs.den);
        let g2 = gcd(rhs.num, self.den);
        let num = (self.num / g1).checked_mul(rhs.num / g2).ok_or(Overflow)?;
        let den = (self.den / g2).checked_mul(rhs.den / g1).ok_or(Overflow)?;
        if num == i128::MIN {
            return Err(Overflow);
        }
        Ok(Rat { num, den })
    }

    pub fn checked_div(self, rhs: Rat) -> Result<Rat, Overflow> {
        debug_assert!(!rhs.is_zero());
        self.checked_mul(Rat::new(rhs.den, rhs.num)?)
    }
}

/// Exact comparison of `a/b` and `c/d` (`b, d > 0`) without overflow, by comparing
/// integer parts and then the inverted remainders (continued-fraction expansion).
fn cmp_fractions(mut a: i128, mut b: i128, mut c: i128, mut d: i128) -> Ordering {
    let mut flipped = false;
    loop {
        let (q1, r1) = (a.div_euclid(b), a.rem_euclid(b));
        let (q2, r2) = (c.div_euclid(d), c.rem_euclid(d));
        let ord = q1.cmp(&q2).then_with(|| match (r1 == 0, r2 == 0) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Ordering::Equal, // undecided: compare the remainders below
        });
        if ord != Ordering::Equal || r1 == 0 {
            return if flipped { ord.reverse() } else { ord };
        }
        // r1/b vs r2/d with both in (0, 1)  <=>  d/r2 vs b/r1 (order reversed).
        (a, b, c, d) = (b, r1, d, r2);
        flipped = !flipped;
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        // Fast path: cross-multiplication usually fits in i128.
        match (self.num.checked_mul(other.den), other.num.checked_mul(self.den)) {
            (Some(left), Some(right)) => left.cmp(&right),
            _ => cmp_fractions(self.num, self.den, other.num, other.den),
        }
    }
}

impl Neg for Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        // Cannot overflow: `num` is never `i128::MIN`.
        Rat { num: -self.num, den: self.den }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(num: i128, den: i128) -> Rat {
        Rat::new(num, den).unwrap()
    }

    #[test]
    fn new_rejects_min_instead_of_panicking() {
        assert_eq!(Rat::new(i128::MIN, -1), Err(Overflow));
        assert_eq!(Rat::new(1, i128::MIN), Err(Overflow));
        assert_eq!(rat(-6, -4), rat(3, 2));
    }

    #[test]
    fn add_and_mul_report_overflow() {
        let big = rat(i128::MAX, 1);
        assert_eq!(big.checked_add(Rat::ONE), Err(Overflow));
        assert_eq!(big.checked_mul(rat(2, 1)), Err(Overflow));
        assert_eq!(rat(1, i128::MAX).checked_add(rat(1, i128::MAX - 1)), Err(Overflow));
        assert_eq!(rat(1, 3).checked_add(rat(1, 6)), Ok(rat(1, 2)));
        assert_eq!(rat(2, 3).checked_mul(rat(3, 4)), Ok(rat(1, 2)));
        assert_eq!(rat(1, 2).checked_div(rat(-1, 4)), Ok(rat(-2, 1)));
    }

    #[test]
    fn cmp_is_exact_when_cross_products_overflow() {
        let a = rat(i128::MAX, i128::MAX - 1); // slightly above 1
        let b = rat(i128::MAX - 2, i128::MAX - 3); // slightly more above 1
        assert_eq!(a.cmp(&b), Ordering::Less);
        assert_eq!(b.cmp(&a), Ordering::Greater);
        assert_eq!(a.cmp(&a), Ordering::Equal);
        assert_eq!(rat(-i128::MAX, 3).cmp(&rat(i128::MAX, 7)), Ordering::Less);
        assert_eq!(rat(-i128::MAX, i128::MAX - 1).cmp(&rat(-i128::MAX + 2, i128::MAX - 3)), Ordering::Greater);
    }

    #[test]
    fn floor_rounds_toward_negative_infinity() {
        assert_eq!(rat(-1, 2).floor(), -1);
        assert_eq!(rat(7, 2).floor(), 3);
        assert_eq!(rat(-i128::MAX, 2).floor(), -(i128::MAX / 2) - 1);
    }
}
