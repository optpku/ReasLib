/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Filtration.ArtinRees.LinearMap
public import Mathlib.Algebra.Module.GradedModule
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated graded cokernels under Artin--Rees perturbations

This leaf owns the explicit degreewise comparison between the associated
graded modules of two cokernels.  The construction uses a common quotient
presentation inside `I ^ n N`; its public endpoint is a degree-preserving
linear equivalence over `Ideal.AssociatedGraded.ring I`.

@stack 07VF
-/

@[expose] public section

open scoped DirectSum Pointwise
open LinearMap

universe u v w x

noncomputable section

namespace Ideal.AssociatedGraded.Cokernel

variable {A : Type u} [CommRing A]
variable {L : Type v} [AddCommGroup L] [Module A L]
variable {M : Type w} [AddCommGroup M] [Module A M]
variable {N : Type x} [AddCommGroup N] [Module A N]

/-- The denominator in the ambient `I ^ n N` presentation of the degree-`n`
associated graded piece of `N ⧸ LinearMap.range g`. -/
@[stacks 07VF "denominator of an associated-graded cokernel piece"]
abbrev denominator (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    Submodule A (stage I N n) :=
  Submodule.comap (stage I N n).subtype
    (stage I N (n + 1) ⊔ LinearMap.range g ⊓ stage I N n)

end Ideal.AssociatedGraded.Cokernel
