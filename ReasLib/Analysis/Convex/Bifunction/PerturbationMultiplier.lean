/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Inequality

/-!
# Supporting multipliers for perturbation values

The marginal value of a bifunction is the infimum over decisions for
each fixed perturbation. A supporting multiplier is a linear functional
whose addition to the marginal makes zero a global minimizer with
finite value. With this sign convention, the negative of the multiplier
satisfies the subgradient inequality at zero.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 29.
-/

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
