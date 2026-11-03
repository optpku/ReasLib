/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FinitePresentation.ValuationRing
public import ReasLib.LinearAlgebra.QuotientByIdeal
public import ReasLib.LinearAlgebra.UniversallyInjective

/-!
# Closed-fiber criteria over valuation rings

This file records injectivity and flat-cokernel criteria for finite modules over local algebras
essentially of finite type over a valuation ring.
-/

@[expose] public section

universe u v w x

namespace LinearMap

section

variable {A : Type u} [CommRing A] [IsDomain A] [ValuationRing A]
variable {B : Type v} [CommRing B] [Algebra A B] [IsLocalRing B]
variable [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B]
variable {N : Type w} [AddCommGroup N] [Module B N] [Module.Finite B N]
variable [Module A N] [IsScalarTower A B N]
variable {M : Type x} [AddCommGroup M] [Module B M] [Module.Finite B M]
variable [Module A M] [IsScalarTower A B M] [Module.Flat A M]

end

end LinearMap

namespace LinearMap.ClosedFiber

end LinearMap.ClosedFiber
