/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Bounded
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Stage
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Quotient
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Acyclic
public import ReasLib.CategoryTheory.Filtration.Biproduct
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import ReasLib.CategoryTheory.Filtration.Complex.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Quasi-isomorphisms of bounded-below finite filtered complexes

This file owns the cochain-level morphism property for bounded-below finite filtered complexes.
It exposes graded-piece and underlying-complex bridges without choosing a localization or
duplicating the homotopy-level owner used by finite filtered derived categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.Finite.Plus

section Basic

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasCokernels C] [CategoryWithHomology (GradedObject ℤ C)]

/-- The morphism property of bounded-below finite filtered cochain maps whose associated-graded
maps are quasi-isomorphisms. -/
@[stacks 05RZ "bounded-below finite filtered cochain quasi-isomorphism"]
abbrev QuasiIso :
    MorphismProperty (CochainComplex.Plus (FilteredObject.Finite.category C)) :=
  fun _ _ f => FilteredObject.Finite.CochainComplex.quasiIso C f.hom

namespace QuasiIso

end QuasiIso

end Basic

namespace QuasiIso

end QuasiIso

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : CochainComplex.Plus (FilteredObject.Finite.category C)}

end Abelian

end CategoryTheory.FilteredObject.Finite.Plus
