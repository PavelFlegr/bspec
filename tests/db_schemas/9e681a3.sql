            CREATE TABLE IF NOT EXISTS layers (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                name        TEXT NOT NULL UNIQUE,
                parent_name TEXT,
                subsystem   TEXT NOT NULL DEFAULT 'Payments',
                sort_order  INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS systems (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                groups_csv  TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS groups (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                parents_csv TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS resources (
                id            INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id      INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name          TEXT NOT NULL,
                is_refinement INTEGER NOT NULL DEFAULT 0,
                initial_state TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS resource_states (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                mapped_to   TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS resource_fields (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                field_type  TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS resource_indexes (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                resource_id INTEGER NOT NULL REFERENCES resources(id) ON DELETE CASCADE,
                is_unique   INTEGER NOT NULL DEFAULT 0,
                columns_csv TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS relations (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                left_type   TEXT NOT NULL,
                right_type  TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS rules (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                body        TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS liveness_rules (
                id            INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id      INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name          TEXT NOT NULL,
                res_name      TEXT NOT NULL,
                from_state    TEXT NOT NULL,
                targets_pipe  TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS permissions (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id    INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                name        TEXT NOT NULL,
                action_name TEXT NOT NULL,
                params_csv  TEXT NOT NULL,
                body        TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS actions (
                id              INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id        INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                system_name     TEXT NOT NULL DEFAULT '',
                name            TEXT NOT NULL,
                is_refinement   INTEGER NOT NULL DEFAULT 0,
                idempotent      INTEGER NOT NULL DEFAULT 0,
                idempotency_key TEXT NOT NULL DEFAULT '',
                timeout_ms      INTEGER NOT NULL DEFAULT 0,
                params_decl     TEXT NOT NULL DEFAULT '',
                return_type     TEXT NOT NULL DEFAULT '',
                faults_csv      TEXT NOT NULL DEFAULT '',
                calls_csv       TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS action_branches (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                action_id   INTEGER NOT NULL REFERENCES actions(id) ON DELETE CASCADE,
                sort_order  INTEGER NOT NULL DEFAULT 0,
                category    TEXT NOT NULL,
                subcode     TEXT NOT NULL DEFAULT '',
                spawns_csv  TEXT NOT NULL DEFAULT '',
                body_txt    TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS events (
                id              INTEGER PRIMARY KEY AUTOINCREMENT,
                layer_id        INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                system_name     TEXT NOT NULL DEFAULT '',
                name            TEXT NOT NULL,
                idempotent      INTEGER NOT NULL DEFAULT 0,
                idempotency_key TEXT NOT NULL DEFAULT '',
                params_decl     TEXT NOT NULL,
                calls_csv       TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS event_handlers (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                event_id    INTEGER NOT NULL REFERENCES events(id) ON DELETE CASCADE,
                sort_order  INTEGER NOT NULL DEFAULT 0,
                state_name  TEXT NOT NULL,
                calls_csv   TEXT NOT NULL DEFAULT '',
                spawns_csv  TEXT NOT NULL DEFAULT '',
                body_txt    TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS delegations (
                id            INTEGER PRIMARY KEY AUTOINCREMENT,
                from_layer_id INTEGER NOT NULL REFERENCES layers(id) ON DELETE CASCADE,
                target_layer  TEXT NOT NULL,
                item_kind     TEXT NOT NULL,
                item_name     TEXT NOT NULL,
                categories    TEXT NOT NULL DEFAULT ''
            );
