module

public import Mathlib
public import GoldenWindowProof.Basic

/-!
# Golden-window conjecture, Theorem 3.2(3) — Palomar Solution

This module repeats every Challenge declaration verbatim (same
names, same types; it does not import Challenge) and delegates
the proof to the `GoldenWindowProof` library, which is the
existing golden-window formalisation ported to the Lean module
system with its four custom axioms removed: the Lu--Steiner--Zou
dimension formula is the `LiteratureHypotheses` hypothesis below,
`zStar_spec` is proved from it, and the two unused axioms were
deleted.  Comparator checks that the theorem below has exactly
the Challenge statement and depends only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace GoldenWindow

open Classical

/-- The golden ratio `φ`.  The window is `1/φ < δ < 2/3`,
equivalently `β = 1/δ ∈ (3/2, φ)`. -/
noncomputable abbrev φ : ℝ := Real.goldenRatio

/-- `X = (2δ - 1)/(δ(1 - δ))` (§2.1 of the paper). -/
noncomputable def X (δ : ℝ) : ℝ := (2 * δ - 1) / (δ * (1 - δ))

/-- The two branches' domains: `L = [0, δX]`, `R = [1, X]`. -/
def L (δ : ℝ) : Set ℝ := Set.Icc 0 (δ * X δ)
def R (δ : ℝ) : Set ℝ := Set.Icc 1 (X δ)

/-- The piecewise map `T(x) = βx` on `L`, `T(x) = β(x - 1)` on
`R`, with `β = 1/δ` (§2.1).  Outside `L ∪ R` the `L` branch is
used; the value there is irrelevant to the survivor set. -/
noncomputable def T (δ x : ℝ) : ℝ :=
  if x ∈ R δ then (x - 1) / δ else x / δ

/-- The survivor set `S = {x ∈ [0, X] : Tⁿx ∈ L ∪ R ∀ n}` (§2.1). -/
def survivorS (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 (X δ) | ∀ n : ℕ, (T δ)^[n] x ∈ L δ ∪ R δ}

/-- The forced path (§2.3): `s₀ = X`, continued formally past the
stopping point by the same two branches. -/
noncomputable def forcedPath (δ : ℝ) : ℕ → ℝ
  | 0 => X δ
  | (k + 1) =>
      if 1 ≤ forcedPath δ k then (forcedPath δ k - 1) / δ
      else forcedPath δ k / δ

/-- The first-return set `Aδ = {k + 1 : sₖ ≥ δX}` (§2.3), read
along the forced path until it stops. -/
def returnSet (δ : ℝ) : Set ℕ :=
  {n | ∃ k, n = k + 1 ∧ δ * X δ ≤ forcedPath δ k ∧
        ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1}

/-- The generating function `Gδ(z) = ∑_{n ∈ Aδ} zⁿ` (§2.3). -/
noncomputable def G (δ z : ℝ) : ℝ := ∑' n : returnSet δ, z ^ (n : ℕ)

/-- `z*(δ)`, a root of `Gδ = 1` in `(0, 1)` chosen by classical
choice when one exists, else `0` (§2.3).  Existence in the window
follows from the dimension-formula hypothesis below. -/
noncomputable def zStar (δ : ℝ) : ℝ :=
  if h : ∃ z ∈ Set.Ioo 0 1, G δ z = 1 then Classical.choose h else 0

/-- The entropy `h(δ) = -log z*(δ)` (§2.3). -/
noncomputable def h (δ : ℝ) : ℝ := -Real.log (zStar δ)

/-- The Hausdorff dimension of `S`, as a real number.  In the
window the dimension formula gives `dimH S < 1`, so
`ENNReal.toReal` loses nothing there. -/
noncomputable def dim (δ : ℝ) : ℝ := (dimH (survivorS δ)).toReal

/-- The golden window `1/φ < δ < 2/3`. -/
def window : Set ℝ := Set.Ioo (1 / φ) (2 / 3)

/-- The single literature hypothesis.  This is Theorem 3.2(1)(2)
of the paper: the dimension formula and the bound, special cases
of Lu–Steiner–Zou.  It is a hypothesis, not an axiom.

The other three axioms of the existing formalisation are not
needed here: the reduction `S = δ⁻¹K` and measure-zero are used
by no advertised theorem, and `zStar_spec` (existence of the
root defining `z*`) is proved in the proof library from this
formula alone (root `z = δ ^ dim δ`). -/
class LiteratureHypotheses : Prop where
  dimension_formula :
    ∀ {δ : ℝ}, δ ∈ window →
      dim δ = h δ / Real.log (1 / δ)
        ∧ dim δ < 1
        ∧ dim δ ∈ Set.Ioo 0 1
        ∧ (∑' n : returnSet δ, δ ^ ((n : ℕ) * dim δ)) = 1
        ∧ ∀ s ∈ Set.Ioo 0 1,
            (∑' n : returnSet δ, δ ^ ((n : ℕ) * s)) = 1 → s = dim δ


/- Transport lemmas: the declarations above repeat the Challenge
surface, while the proof library uses the `GoldenWindowProof`
namespace.  The bodies are identical, but the recursive
`forcedPath` is not definitionally equal across the two
namespaces, so the identification is proved definition by
definition and the main theorem is transported along it. -/

theorem φ_eq_proof : φ = GoldenWindowProof.φ := rfl

theorem X_eq_proof : X = GoldenWindowProof.X := rfl

theorem L_eq_proof : L = GoldenWindowProof.L := rfl

theorem R_eq_proof : R = GoldenWindowProof.R := rfl

theorem T_eq_proof : T = GoldenWindowProof.T := rfl

theorem survivorS_eq_proof : survivorS = GoldenWindowProof.survivorS := rfl

theorem forcedPath_eq_proof :
    forcedPath = GoldenWindowProof.forcedPath := by
  funext δ k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [forcedPath, GoldenWindowProof.forcedPath, ih]

theorem returnSet_eq_proof : returnSet = GoldenWindowProof.returnSet := by
  funext δ
  simp only [returnSet, GoldenWindowProof.returnSet, X_eq_proof,
    forcedPath_eq_proof]

theorem G_eq_proof : G = GoldenWindowProof.G := by
  funext δ z
  unfold G GoldenWindowProof.G
  rw [returnSet_eq_proof]

theorem zStar_eq_proof : zStar = GoldenWindowProof.zStar := by
  funext δ
  simp only [zStar, GoldenWindowProof.zStar, G_eq_proof]

theorem h_eq_proof : h = GoldenWindowProof.h := by
  funext δ
  simp only [h, GoldenWindowProof.h, zStar_eq_proof]

theorem dim_eq_proof : dim = GoldenWindowProof.dim := by
  funext δ
  simp only [dim, GoldenWindowProof.dim, survivorS_eq_proof]

theorem window_eq_proof : window = GoldenWindowProof.window := rfl

/-- Theorem 3.2(3) of the paper, conditional on the
Lu–Steiner–Zou dimension formula: along the curve where base and
hole move together, the Hausdorff dimension of the survivor set
is strictly increasing and continuous on the golden window, with
end limits `0` at `δ ↓ 1/φ` and `1` at `δ ↑ 2/3`. -/
theorem theorem_3_2_3_along_curve [LiteratureHypotheses] :
    StrictMonoOn dim window
      ∧ ContinuousOn dim window
      ∧ Tendsto dim (𝓝[>] (1 / φ)) (𝓝 0)
      ∧ Tendsto dim (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) := by
  letI : GoldenWindowProof.LiteratureHypotheses := ⟨by
    intro δ hδ
    have hδ' : δ ∈ window := window_eq_proof.symm ▸ hδ
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      LiteratureHypotheses.dimension_formula hδ'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [dim_eq_proof, h_eq_proof] using h1
    · simpa [dim_eq_proof] using h2
    · simpa [dim_eq_proof] using h3
    · rwa [returnSet_eq_proof, dim_eq_proof] at h4
    · rwa [returnSet_eq_proof, dim_eq_proof] at h5⟩
  have key := GoldenWindowProof.theorem_3_2_3_along_curve
  rwa [← dim_eq_proof, ← window_eq_proof, ← φ_eq_proof] at key

end GoldenWindow

end
