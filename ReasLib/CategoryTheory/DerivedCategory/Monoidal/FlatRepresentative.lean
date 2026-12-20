/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Flat representatives in a derived category

This file owns the presentation-independent predicate that a derived object admits a
termwise-flat cochain representative supported in a prescribed interval.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C]

/-- The object property of admitting a termwise-flat cochain representative supported in
`[a, b]`. -/
@[stacks 08G1 "abstract flat-representative property"]
def flatRepresentativeIn (a b : ℤ) : ObjectProperty (DerivedCategory C) :=
  fun E ↦ ∃ (K : CochainComplex C ℤ) (_ : E ≅ DerivedCategory.Q.obj K),
    K.IsStrictlyGE a ∧ K.IsStrictlyLE b ∧ HomologicalComplex.IsTermwiseFlat K

/-- Object-level spelling of membership in the flat-representative property. -/
abbrev HasFlatRepresentativeIn (E : DerivedCategory C) (a b : ℤ) : Prop :=
  flatRepresentativeIn (C := C) a b E

end

end CategoryTheory.DerivedCategory
