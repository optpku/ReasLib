/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.Opposite
public import Mathlib.CategoryTheory.Localization.Prod
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.CategoryTheory.Linear.Opposite

/-!
# Derived Hom and right-derived mapped Hom

This file owns the `D(R)`-valued enriched Hom bifunctor on a DG homotopy category. Given any
localization of that category, total right derivation in both variables produces `RHom` on
arbitrary localized objects. It also records the separate operation of right-deriving the Hom
bifunctor after an `R`-linear DG functor.

The latter target is the right derived functor of `Hom(F(-), F(-))`. It is not, without further
compatibility hypotheses, the composite of `RHom` with a left-derived functor of `F`. Keeping
these constructions distinct prevents a right-derived replacement in the second variable from
being mistaken for the property-(P) replacement used to compute a left-derived tensor functor.

The construction is independent of resolutions and of any particular DG category. Concrete
property-(P), K-projective, or K-injective models belong in downstream computation modules.
-/

@[expose] public section

noncomputable section

universe u v w h d e

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedCategory.HomComplex.Derived

variable {R : Type u} [CommRing R]
variable {A : Type v} {B : Type w}
variable [DA : DifferentialGradedCategory.{u, v, h} R A]
variable [DB : DifferentialGradedCategory.{u, w, h} R B]
variable [HasDerivedCategory (ModuleCat.{h} R)]

variable {D : Type d} [Category.{e} D]

namespace RHom

section SeparateVariables

section Additive

variable [Preadditive D] 

end Additive

section Linear

variable [Preadditive D] [Linear R D] 

end Linear

end SeparateVariables

end RHom

namespace RightDerivedMap

end RightDerivedMap

end DifferentialGradedCategory.HomComplex.Derived
