module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-- For a real exponent `p`, the epigraph of `x ↦ 1 / Real.rpow x p` on the open positive
ray, where the height function is viewed as `WithTop ℝ`-valued. -/
noncomputable abbrev Real.invRpowEpigraph (p : ℝ) : Set (ℝ × ℝ) :=
  constrainedEpigraph (Set.Ioi (0 : ℝ))
    (fun x : ℝ ↦ ((1 / Real.rpow x p : ℝ) : WithTop ℝ))

/-- For any real `p`, a point `(x, t)` belongs to the reciprocal real-power epigraph exactly
when `x` is positive and `t` is at least `1 / Real.rpow x p`. -/
@[simp] theorem Real.mem_invRpowEpigraph_iff {p x t : ℝ} :
    (x, t) ∈ Real.invRpowEpigraph p ↔
      0 < x ∧ t ≥ 1 / Real.rpow x p := by
  rw [Real.invRpowEpigraph, mem_constrainedEpigraph_iff, WithTop.coe_le_coe]
  rfl
