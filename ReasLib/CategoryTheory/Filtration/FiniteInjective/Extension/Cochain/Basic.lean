/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Extension
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Below Cochain Functors of Finite Filtered Extensions

This file owns the bounded-below cochain functor induced by an additive filtered extension.
Associated-graded and forgetful comparisons live in separate leaves, so downstream users can
import only the structural view they need.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.FilteredObject.Finite.FilteredInjective

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]

namespace Extension

/-- The bounded-below cochain functor induced termwise by an additive filtered extension. -/
@[stacks 05U1 "bounded-below cochain functor of a filtered extension"]
def cochain {T : A ⥤+ B} (E : Extension T) :
    CochainComplex.Plus (category A) ⥤
      CochainComplex.Plus (FilteredObject.Finite B ℤᵒᵖ) :=
  E.functor.obj.mapCochainComplexPlus

end Extension

end CategoryTheory.FilteredObject.Finite.FilteredInjective
