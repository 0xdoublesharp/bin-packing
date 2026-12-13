# bin-packing

[Plots of material use](docs/benchmark-material.svg) · [Solver timings](docs/benchmark-speed.svg) · [Releases](https://github.com/0xdoublesharp/bin-packing/releases)

Rust solvers for linear stock, rectangular sheets, boxes and irregular nesting.

| Package | API | Executable examples |
| --- | --- | --- |
| [Rust](https://crates.io/crates/bin-packing) | [Rustdoc](https://docs.rs/bin-packing) | [Rust tests](crates/bin-packing/tests/public_examples.rs) |
| [Node.js](bindings/node/README.md) | [TypeScript](bindings/node/wrapper.d.ts) | [Node tests](bindings/test/docs-examples.cjs) |
| [WebAssembly](bindings/wasm/README.md) | [TypeScript](bindings/wasm/types/bin_packing_wasm.d.ts) | [Browser tests](bindings/test/package-browser.cjs) |

Run `python3 -B scripts/check-docs.py --reference` for the package exports, tool versions and serialized defaults of this checkout.

## Moving cut planning

This branch moves saw schedules, router operations and physical offcut reuse to the sibling `cut-planning` project. Published versions retain their original APIs. For existing Rust imports, use a dependency alias and enable the dimensions you need.

```toml
[dependencies]
bin-packing = { package = "cut-planning", path = "../cut-planning", features = ["three-d", "irregular", "parallel"] }
```

For JavaScript, import `plan1dCuts`, `plan2dCuts` and `plan2dSawCuts` from the local `@0xdoublesharp/cut-planning` build. Keep solver imports here.

[Checks](AGENTS.md) · [Release operations](docs/releasing.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md) · [MIT license](LICENSE)
