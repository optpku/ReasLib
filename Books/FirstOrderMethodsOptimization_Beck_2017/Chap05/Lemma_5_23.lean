module
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Topology


public import ReasLib.Analysis.Convex.IntrinsicInterior

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Lemma 5.23: line segment principle for relative interior. If `C` is convex, `x` lies in the
relative interior of `C`, `y` lies in the closure of `C`, and `0 < t ≤ 1`, then
`t • x + (1 - t) • y` also lies in the relative interior of `C`. -/
#check (Convex.combo_intrinsicInterior_closure_mem_intrinsicInterior :
    {C : Set E} → (hC : Convex ℝ C) → {x y : E} →
    (hx : x ∈ intrinsicInterior ℝ C) → y ∈ closure C → {t : ℝ} →
    0 < t → t ≤ 1 → t • x + (1 - t) • y ∈ intrinsicInterior ℝ C)
