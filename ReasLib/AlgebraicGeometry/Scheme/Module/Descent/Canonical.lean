/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Canonical descent data for quasi-coherent modules

Quasi-coherent modules on a scheme restrict to canonical descent data along any indexed family
of scheme morphisms. Effectivity is membership in the essential image of this restriction
functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.QCoh

variable {I : Type v} {S : Scheme.{u}} (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S)

namespace canonicalFunctor

end canonicalFunctor

namespace DescentData

end DescentData

end AlgebraicGeometry.Scheme.QCoh

namespace AlgebraicGeometry.Scheme.QCoh.DescentData

variable {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}

namespace IsEffective

end IsEffective

end AlgebraicGeometry.Scheme.QCoh.DescentData
