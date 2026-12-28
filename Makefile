ROX ?= rox
export ROX

.PHONY: test lint prove rox controls compatibility den den-script check
.NOTPARALLEL:

test:
	cargo test --workspace --locked

lint:
	cargo fmt --all --check
	cargo clippy --workspace --locked --all-targets -- -D warnings

prove: test
	rat --offline prove --locked --json
	cargo test --locked --test rattle -- --ignored --nocapture --test-threads=1

rox:
	cargo run --quiet --locked --bin check-rox

controls:
	cargo test --locked --bin check-rox -- --ignored --nocapture --test-threads=1

compatibility:
	cargo test --locked --test compatibility -- --ignored --nocapture --test-threads=1

den:
	cargo test --locked --test den -- --ignored --nocapture --test-threads=1

den-script:
	cargo test --locked --test den_script -- --ignored --nocapture --test-threads=1

check: lint prove rox controls compatibility
