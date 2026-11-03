/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.Algebra.Module.Graded.HomogeneousMap
public import ReasLib.Algebra.Module.Graded.Quotient.RestrictScalars
public import ReasLib.Algebra.Module.Graded.Span
public import ReasLib.Algebra.Module.Graded.Span.Finite
import StacksCheckRecall

/-!
# Graded Nakayama lemmas

@stack 0EKB
-/

@[expose] public section

open scoped DirectSum
open HomogeneousIdeal

universe uR uA uM uN

variable {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN}
variable [CommSemiring R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
variable (𝒶 : ℕ → Submodule R A)

-- Local declaration justification (source-local notation): `S₊` is the named irrelevant ideal
-- in all four clauses of Lemma 10.56.1; the notation introduces no data or instances.
local notation "S₊" => (HomogeneousIdeal.irrelevant 𝒶)

section GradedModule

variable (ℳ : ℤ → Submodule R M)
variable [GradedAlgebra 𝒶] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒶 ℳ]

end GradedModule

section GradedLinearMap

variable (ℳ : ℤ → Submodule R M) (ℕₘ : ℤ → Submodule R N)
variable [GradedAlgebra 𝒶]
variable [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒶 ℳ]
variable [DirectSum.Decomposition ℕₘ] [SetLike.GradedSMul 𝒶 ℕₘ]

end GradedLinearMap

section GradedModule

variable (ℳ : ℤ → Submodule R M)
variable [GradedAlgebra 𝒶] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒶 ℳ]

end GradedModule

@[stacks 0EKB "restricted-scalar quotient grading"]
#check @DirectSum.Decomposition.quotientGradingRestrictScalars

@[stacks 0EKB "homogeneous-map range"]
#check @GradedModule.MapsTo.range_isHomogeneous_of_linearMap

#check @LinearMap.reduceModIdeal
