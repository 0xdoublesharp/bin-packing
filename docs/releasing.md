# Publishing

1. Update coverage and run `python3 -B scripts/release_graphics.py --refresh` on the measurement host. Commit the SVGs only.
2. Verify [CI](../.github/workflows/checks.yml) and [Lean](../.github/workflows/proofs.yml) on `main`. Dispatch proofs manually if skipped.
3. Push `vMAJOR.MINOR.PATCH` or run [Release](../.github/workflows/ci.yml) on that tag. Both publish to crates.io, npm, and GitHub. Release reruns CI, reuses tested Linux x64, loader, and WASM artifacts, and builds five more targets.
4. Verify the tag, registry versions, exact native dependencies, and docs.rs before rehearsing Cut Planning. Retry missing uploads from the same build. Published corrections need a new version.

## Trusted publishing

Use GitHub OIDC for `0xdoublesharp/bin-packing`, `ci.yml`, blank environment, `id-token: write`. Store no tokens.
Check trusted publishing in [crate](https://crates.io/docs/trusted-publishing) and [npm](https://docs.npmjs.com/trusted-publishers/) settings for the wrapper, WASM, and six native packages. Keep working entries. New npm entries expire after two days without publishing.
