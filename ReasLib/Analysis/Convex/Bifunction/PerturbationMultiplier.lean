module

public import ReasLib.Analysis.Convex.Subdifferential.Inequality

@[expose] public section

/-- The value of a perturbation is the infimum over its feasible decision
variable. Both infinite extended-real values are allowed. -/
noncomputable def Bifunction.marginalValue {U X : Type*} (F : U → X → EReal) (u : U) : EReal :=
  sInf (Set.range (F u))

namespace ERealFunction

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- A linear perturbation penalty supports a finite value at zero when adding it
to the perturbed objective makes zero a global minimizer. -/
def IsSupportingMultiplier (p : U → EReal) (g : Module.Dual ℝ U) : Prop :=
  p 0 ≠ ⊤ ∧ p 0 ≠ ⊥ ∧ ∀ u, p 0 ≤ p u + (g u : EReal)

/-- At a finite base value the multiplier condition is the affine subgradient
inequality with the opposite sign. -/
theorem isSupportingMultiplier_iff_neg_mem_slopeSet {p : U → EReal}
    (hfin : p 0 ≠ ⊤ ∧ p 0 ≠ ⊥) (g : Module.Dual ℝ U) :
    IsSupportingMultiplier p g ↔ -g ∈ subgradientInequalitySet p 0 := by
  rw [neg_mem_subgradientInequalitySet_zero_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfin.1, hfin.2, h⟩⟩

end ERealFunction
