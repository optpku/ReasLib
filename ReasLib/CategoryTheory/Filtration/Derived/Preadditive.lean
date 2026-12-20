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

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective
public import ReasLib.CategoryTheory.Filtration.Derived.Quotient
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Normalization for Finite Filtered Derived Categories

The finite-filtered category has a canonical preadditive structure and the canonical pointwise
zero morphisms inherited by its full subcategory. This module uses those lower-level owners to
form the homotopy image of a bounded-below filtered-injective complex directly. Downstream APIs
therefore use the canonical finite filtered homotopy category without transports of additive data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.ObjectProperty
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory

namespace FilteredObject

namespace FiniteDerived

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C]

namespace Homotopy

/-- The canonical homotopy category of finite filtered cochain complexes. Its additive structure
is the one induced by `FilteredObject.Finite.preadditive`, so it is stable across downstream
abelian assumptions. -/
@[stacks 05TX "finite filtered homotopy category"]
abbrev Category : Type (max u v) :=
  HomotopyCategory (FilteredObject.Finite C ℤᵒᵖ) (ComplexShape.up ℤ)

/-- The quotient functor from finite filtered cochain complexes to their canonical homotopy
category.  This pins the canonical finite-filtered preadditive structure once, rather than making
downstream declarations expose an explicit `@HomotopyCategory.quotient` term. -/
@[stacks 05TX "finite filtered homotopy category"]
abbrev quotient :
    CochainComplex (FilteredObject.Finite C ℤᵒᵖ) ℤ ⥤ Category C :=
  HomotopyCategory.quotient (FilteredObject.Finite C ℤᵒᵖ) (ComplexShape.up ℤ)

end Homotopy

namespace FilteredInjective

/-- The homotopy image of bounded-below finite filtered-injective complexes in the canonical
finite filtered homotopy category. -/
@[stacks 05TX "finite filtered injective homotopy image"]
noncomputable def homotopy :
    CochainComplex.FilteredInjectivePlus C ⥤ Homotopy.Category C :=
  CochainComplex.FilteredInjectivePlus.ι C ⋙ Homotopy.quotient C

variable {C}

/-- The canonical finite filtered homotopy object represented by a bounded-below filtered-injective
complex. -/
@[stacks 05TX "finite filtered injective homotopy image"]
noncomputable def homotopyObj
    (I : CochainComplex.FilteredInjectivePlus C) : Homotopy.Category C :=
  (homotopy C).obj I

end FilteredInjective

namespace Locality

variable {C}

end Locality

end FiniteDerived

end FilteredObject

end CategoryTheory
