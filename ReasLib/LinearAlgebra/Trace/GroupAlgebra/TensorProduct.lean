/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Ring.CommutatorQuotient.Equiv
public import ReasLib.Algebra.Module.TensorProduct.Diagonal.End
public import ReasLib.LinearAlgebra.Trace.GroupAlgebra

/-!
# G-traces of mixed-ring tensor endomorphisms
-/

@[expose] public section

open Ring TensorProduct
open scoped MonoidAlgebra TensorProduct Ring

noncomputable section

universe u v w p m

namespace LinearMap.FiniteProjective

variable {A : Type u} {Λ : Type v} {G : Type w} {P : Type p} {M : Type m}
variable [CommRing A] [Ring Λ] [Algebra A Λ] [Group G]
variable [AddCommGroup P] [Module A P] [Module (A[G]) P] [IsScalarTower A (A[G]) P]
variable [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]
variable [Module (Λ[G]) M] [IsScalarTower Λ (Λ[G]) M]
variable [Module.Finite (A[G]) P] [Module.Projective (A[G]) P]
variable [Module.Finite Λ M] [Module.Projective Λ M]

end LinearMap.FiniteProjective
