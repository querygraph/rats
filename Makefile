PYTHON ?= python3
ROX ?= rox
export ROX

.PHONY: test lint prove rox controls compatibility check
.NOTPARALLEL:

test:
	cargo test --workspace --locked
	$(PYTHON) -m unittest discover -s tests -p 'test_*.py'

lint:
	cargo fmt --all --check
	cargo clippy --workspace --locked --all-targets -- -D warnings

prove: test
	rat --offline prove --locked --json
	cargo test --locked --test rattle -- --ignored --nocapture --test-threads=1

rox:
	$(PYTHON) tools/check-rox.py

controls:
	RATS_LIVE_ROX=1 $(PYTHON) -m unittest discover -s tests -p 'test_rox.py' -k LiveControls -v

compatibility:
	cargo test --locked --test compatibility -- --ignored --nocapture --test-threads=1

check: lint prove rox controls compatibility
