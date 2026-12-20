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

public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Filtered Complex Category

This module owns the category of cochain complexes in finite filtered objects and the concrete
bridges from termwise finite filtered complexes.  It keeps finiteness evidence at the object
boundary, so downstream constructions do not repeatedly rebuild full-subcategory witnesses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

namespace FilteredObject.Finite

/-- The category of cochain complexes whose terms carry finite filtrations. -/
@[stacks 05TW "finite filtered complex category"]
abbrev CochainComplex (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] :=
  _root_.CochainComplex (FilteredObject.Finite C ℤᵒᵖ) ℤ

namespace CochainComplex

/-- The inclusion from finite filtered complexes to all filtered complexes. -/
@[stacks 05TW "finite filtered complex inclusion"]
abbrev inclusion (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] :
    FilteredObject.Finite.CochainComplex C ⥤ FilteredComplex C :=
  (FilteredObject.Finite.inclusion C ℤᵒᵖ).mapHomologicalComplex (ComplexShape.up ℤ)

end CochainComplex
end FilteredObject.Finite

namespace FilteredComplex.Finite

/-- Regard a filtered complex with termwise finite filtrations as a complex in finite filtered
objects. -/
@[stacks 05TW "termwise finite filtered complex"]
def lift (K : FilteredComplex C) (hK : K.HasFiniteFiltrations) :
    FilteredObject.Finite.CochainComplex C :=
  { X n := ⟨K.X n, hK n⟩
    d i j := ObjectProperty.homMk (K.d i j)
    shape i j hij := by
      simp [K.shape i j hij]
    d_comp_d' i j k hij hjk := by
      ext
      simp [K.d_comp_d' i j k hij hjk] }

/-- Lift a map between termwise finite filtered complexes to a map in the finite filtered complex
category. -/
@[stacks 05TW "termwise finite filtered complex map"]
def liftMap {K L : FilteredComplex C} (hK : K.HasFiniteFiltrations)
    (hL : L.HasFiniteFiltrations) (f : K ⟶ L) :
    lift K hK ⟶ lift L hL :=
  { f n := ObjectProperty.homMk (f.f n)
    comm' i j hij := by
      ext1
      exact f.comm' i j hij }

/-- Lift a map from a termwise finite filtered complex to a complex already presented in the
finite filtered complex category. -/
@[stacks 05TW "termwise finite filtered complex lift"]
def liftMapTo {K : FilteredComplex C} (hK : K.HasFiniteFiltrations)
    {L : FilteredObject.Finite.CochainComplex C}
    (f : K ⟶ (FilteredObject.Finite.CochainComplex.inclusion C).obj L) :
    lift K hK ⟶ L :=
  { f n := ObjectProperty.homMk (f.f n)
    comm' i j hij := by
      ext1
      exact f.comm' i j hij }

end FilteredComplex.Finite

end CategoryTheory
