/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative

/-!
# Lower-bounded K-flat representatives in a derived category

This leaf adds the K-flat lower-bounded presentation predicate to the interval-only flat
representative core.  Consumers of finite intervals therefore do not inherit K-flat machinery.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C]
variable [MonoidalPreadditive C]
variable [(curriedTensor C).Additive]
variable [∀ X : C, ((curriedTensor C).obj X).Additive]

/-- The object property of admitting a K-flat, termwise-flat cochain representative supported
in degrees `≥ a`. -/
@[stacks 0F1M "abstract lower-bounded flat representative property"]
def flatRepresentativeGE (a : ℤ) : ObjectProperty (DerivedCategory C) :=
  fun E ↦ ∃ (K : CochainComplex C ℤ) (_ : E ≅ DerivedCategory.Q.obj K),
    K.IsStrictlyGE a ∧ K.IsKFlat ∧ HomologicalComplex.IsTermwiseFlat K

/-- Object-level spelling of membership in the lower-bounded flat-representative property. -/
abbrev HasFlatRepresentativeGE (E : DerivedCategory C) (a : ℤ) : Prop :=
  flatRepresentativeGE (C := C) a E

end CategoryTheory.DerivedCategory
