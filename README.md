# Golden-window conjecture, Theorem 3.2(3) — conditional Lean formalisation

Palomar Registry submission project for Theorem 3.2(3) of
Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game* (Figshare DOI
10.6084/m9.figshare.35050300, a non-peer-reviewed preprint).

Along the curve where base and hole move together, the Hausdorff
dimension of the survivor set of the β-transformation with a hole
is strictly increasing and continuous on the golden window
`1/φ < δ < 2/3`, with end limits `0` at `δ ↓ 1/φ` and `1` at
`δ ↑ 2/3`.

The statement is **conditional**: the Lu–Steiner–Zou dimension
formula (Theorem 3.2(1)(2) of the paper, special cases of their
results, doi:10.1112/blms.70344) is an explicit hypothesis
(`LiteratureHypotheses`), not an axiom and not proved here.
The equilibrium-payoff set of the conjecture and box dimension
are not formalised.  See `formalization.yaml` for provenance,
automation disclosure and fidelity divergences.

## Layout

- `Challenge.lean` — the auditable statement surface (definitions,
  the `LiteratureHypotheses` class, and Theorem 3.2(3) with a
  deliberate `sorry`).
- `Solution.lean` — the same declarations, proved by delegation to
  the proof library.
- `GoldenWindowProof/Basic.lean` — the proof library: the existing
  golden-window formalisation ported to the Lean module system,
  with its four custom axioms removed (the dimension formula
  became the hypothesis above, `zStar_spec` is proved from it, and
  two unused axioms were deleted).  Theorems A–D of the paper are
  formalised in the existing development and are not part of this
  entry.
- `comparator.json` — Comparator configuration: the main theorem
  and the Challenge definitions, permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`.

## Checking

```sh
lake exe cache get
lake build
lake comparator
```

`lake build` builds the library, Challenge (with its deliberate
`sorry` warning) and Solution.  `lake comparator` judges Solution
against Challenge in a sandbox: same statement and definitions,
no axioms beyond the three standard ones, kernel replay.

Toolchain: `leanprover/lean4:v4.35.0-rc2` with the matching
Mathlib, pinned in `lean-toolchain` and `lake-manifest.json`.

## Licence

MIT.  See `LICENSE` at the repository root.
