/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.NullspaceConvergence
public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError
public import ReasLib.Analysis.InverseProblems.NoiseAmplification

/-!
# Vanishing nullspace components in Chapter 7

The nullspace component of a fixed input along the operator family `K n`
vanishes asymptotically when its orthogonal projections onto the kernels of
`K n` converge to zero.
-/

section Nullspace

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/- vogel | Chap07.Remark_7_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_12.Nullspace -/
#check (_root_.FilterRegularization.HasVanishingNullspaceComponent :
  (K : ℕ → H →L[ℝ] F) → (fTrue : H) → Prop)

#check (_root_.FilterRegularization.hasVanishingNullspaceComponent_iff :
  ∀ (K : ℕ → H →L[ℝ] F) (fTrue : H),
    _root_.FilterRegularization.HasVanishingNullspaceComponent K fTrue ↔
      Filter.Tendsto (fun n ↦ _root_.FilterRegularization.nullspaceComponent (K n) fTrue)
        Filter.atTop (nhds 0))

end Nullspace
