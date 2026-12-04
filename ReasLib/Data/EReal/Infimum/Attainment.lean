module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open Filter Topology

namespace EReal

/-- Membership in every shrinking approximate sublevel at a finite restricted infimum
characterizes a minimizer. -/
theorem eq_iInf_of_le_approx {α : Type*} {f : α → EReal} (x : α)
    (ht : (⨅ y, f y) ≠ ⊤) (hb : (⨅ y, f y) ≠ ⊥)
    (h : ∀ k : ℕ, f x ≤ ((((⨅ y, f y).toReal + 1 / (k + 1 : ℝ)) : ℝ) : EReal)) :
    f x = ⨅ y, f y := by
  apply le_antisymm _ (iInf_le f x)
  rw [← EReal.coe_toReal ht hb]
  apply ge_of_tendsto' (x := atTop) (f := fun k : ℕ => (((⨅ y, f y).toReal + 1 / (k + 1 : ℝ) : ℝ) : EReal)) _ h
  apply EReal.tendsto_coe.mpr
  simpa using (tendsto_const_nhds (x := (⨅ y, f y).toReal)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end EReal
