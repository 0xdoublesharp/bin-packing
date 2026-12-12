# Changelog

The Rust crate, Node.js package, WebAssembly package, and native binaries
share a version. See the linked release notes for compatibility details.

## [0.7.0](docs/releases/v0.7.0.md)

### Added

- Choose a larger 2D search budget with `solve_2d_restarted` or
  `solve_2d_refined`. Node.js and WebAssembly expose `solve2dRestarted`
  and `solve2dRefined` with matching TypeScript declarations.
- Check more 1D minimum-count claims and slicing-tree invariants in Lean.

### Changed

- Reuse repeated cutting patterns, match complementary bar lengths, and
  repack partly filled bars in the default 1D search.
- Try exact sheet covers and reuse work across rotations. Single-stock 2D
  bounds can account for the blade gap when edge relief is disabled.
- Combine boxes with matching faces in allowed orientations and retry
  incomplete space assignments in the 3D search.
- Default searches may return different layouts, offcuts, or algorithm names
  for the same inputs. The new 2D restart and refinement budgets are opt-in.

### Fixed

- Replace withdrawn lockfile versions of Serde and pin-project-lite with
  Serde 1.0.230 and pin-project-lite 0.2.19.
- Enforce irregular-part spacing and containment at contact boundaries.
- Reject invalid rotation masks and unsafe numeric inputs. Respect inventory
  limits and blade gaps when constructing and checking layouts.

## Earlier releases

- [0.6.2](docs/releases/v0.6.2.md) introduced the pinned Lean certificate suite.
- [0.6.1](docs/releases/v0.6.1.md) updated dependencies and native package documentation.
- [0.6.0](docs/releases/v0.6.0.md) added irregular nesting, staged cutting,
  stack loading, and explicit objectives.
- [0.5.0](docs/releases/v0.5.0.md) added bounded searches and offcut reuse planning.
- [0.4.0](docs/releases/v0.4.0.md) added workpiece-aware saw planning.
