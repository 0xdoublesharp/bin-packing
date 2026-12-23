# Publishing

1. Match the versions in the workspace, both Cargo lockfiles, and both npm manifests. Measure [coverage](../scripts/check-coverage.py).
2. Run `python3 -B scripts/release_graphics.py --refresh` on the measurement host. Check totals against the README. Commit both SVGs. Verify with `--check-release vMAJOR.MINOR.PATCH`.
3. Check [CI](../.github/workflows/checks.yml), coverage, and [Lean](../.github/workflows/proofs.yml) on the exact main commit. Dispatch skipped workflows.
4. Push its stable tag. [Release](../.github/workflows/ci.yml) tests and publishes the crate, six native packages, Node wrapper, WASM, and GitHub release.
5. Verify registry versions, native dependency pins, provenance, and docs.rs before testing Cut Planning. Add changes, upgrade steps, coverage, and benchmark tool versions to the release notes. Retry only missing uploads. Published corrections need a new version.

Use GitHub OIDC for `0xdoublesharp/bin-packing`, `ci.yml`, blank environment, and `id-token: write`. Configure trusted publishing for the crate and all eight npm packages. Store no tokens.
