/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Nullspace

/-!
# Vanishing nullspace components

For a sequence of forward operators, the nullspace component of a fixed target at
each index is its orthogonal projection onto the corresponding kernel. The
vanishing-nullspace condition requires these projections to converge in norm to
zero as the index tends to infinity.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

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
