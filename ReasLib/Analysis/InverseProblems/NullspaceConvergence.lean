module

public import ReasLib.Analysis.InverseProblems.Nullspace

public section

namespace FilterRegularization

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nullspace component of `fTrue` vanishes asymptotically along `K` when the orthogonal
projections of `fTrue` onto the kernels of `K n` converge to zero as `n` tends to infinity. -/
abbrev HasVanishingNullspaceComponent (K : ℕ → H →L[ℝ] F) (fTrue : H) : Prop :=
  Filter.Tendsto (fun n ↦ nullspaceComponent (K n) fTrue) Filter.atTop (nhds 0)

/-- Vanishing of the nullspace component along `K` is equivalent to convergence to zero of
the sequence of kernel projections of `fTrue`. -/
@[simp] theorem hasVanishingNullspaceComponent_iff
    (K : ℕ → H →L[ℝ] F) (fTrue : H) :
    HasVanishingNullspaceComponent K fTrue ↔
      Filter.Tendsto (fun n ↦ nullspaceComponent (K n) fTrue) Filter.atTop (nhds 0) :=
  Iff.rfl

end FilterRegularization
