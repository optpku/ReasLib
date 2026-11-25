module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Real

/-- The hypograph of the real power with exponent `p` over the nonnegative ray, in
height-first coordinates `(x, t)`. It is the zero sublevel set of the gap
`x - Real.rpow t p` on `ℝ × [0, ∞)`. -/
abbrev rpowHypograph (p : ℝ) : Set (ℝ × ℝ) :=
  constrainedSublevelSet (Set.univ ×ˢ Set.Ici (0 : ℝ))
    (fun xt : ℝ × ℝ ↦ ((xt.1 - Real.rpow xt.2 p : ℝ) : WithTop ℝ))
    0

/-- A height-base pair belongs to the real-power hypograph exactly when its base is
nonnegative and its height is at most the real power of the base. -/
@[simp] theorem mem_rpowHypograph_iff {p x t : ℝ} :
    (x, t) ∈ rpowHypograph p ↔ 0 ≤ t ∧ x ≤ Real.rpow t p := by
  rw [rpowHypograph, mem_constrainedSublevelSet_iff]
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_Ici, true_and, WithTop.coe_le_coe, sub_nonpos]

end Real
