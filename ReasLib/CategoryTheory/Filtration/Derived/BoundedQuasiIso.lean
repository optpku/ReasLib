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

public import ReasLib.CategoryTheory.Filtration.Derived.Triangulated
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Naturality.Plus
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded Quasi-isomorphisms of Finite Filtered Complexes

This module owns the restrictions of finite filtered quasi-isomorphisms and finite filtered
acyclic complexes to bounded-below, bounded-above, and bounded homotopy categories.  The actual
localization functors are in `BoundedLocalization` so clients that only need the morphism and
object properties do not import derived-category t-structure infrastructure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty CategoryTheory.ObjectProperty
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory

namespace FilteredObject

namespace FiniteDerived

section Restriction

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasCokernels C]
  [CategoryWithHomology (GradedObject ℤ C)]

namespace Plus

/-- Finite filtered quasi-isomorphisms on the bounded-below homotopy category. -/
@[stacks 05S6 "finite filtered bounded quasi-isomorphism"]
abbrev QuasiIso : MorphismProperty (HomotopyCategory.Plus (FilteredObject.Finite C ℤᵒᵖ)) :=
  (FilteredObject.Finite.Homotopy.quasiIso C).inverseImage (HomotopyCategory.plus (FilteredObject.Finite C ℤᵒᵖ)).ι

/-- Finite filtered acyclic complexes on the bounded-below homotopy category. -/
@[stacks 05S6 "finite filtered bounded acyclic complex"]
abbrev Acyclic : ObjectProperty (HomotopyCategory.Plus (FilteredObject.Finite C ℤᵒᵖ)) :=
  (FilteredObject.Finite.Homotopy.acyclic C).inverseImage (HomotopyCategory.plus (FilteredObject.Finite C ℤᵒᵖ)).ι

end Plus

namespace Minus

/-- Finite filtered quasi-isomorphisms on the bounded-above homotopy category. -/
@[stacks 05S6 "finite filtered bounded quasi-isomorphism"]
abbrev QuasiIso : MorphismProperty (HomotopyCategory.Minus (FilteredObject.Finite C ℤᵒᵖ)) :=
  (FilteredObject.Finite.Homotopy.quasiIso C).inverseImage (HomotopyCategory.minus (FilteredObject.Finite C ℤᵒᵖ)).ι

/-- Finite filtered acyclic complexes on the bounded-above homotopy category. -/
@[stacks 05S6 "finite filtered bounded acyclic complex"]
abbrev Acyclic : ObjectProperty (HomotopyCategory.Minus (FilteredObject.Finite C ℤᵒᵖ)) :=
  (FilteredObject.Finite.Homotopy.acyclic C).inverseImage (HomotopyCategory.minus (FilteredObject.Finite C ℤᵒᵖ)).ι

end Minus

namespace Bounded

/-- Finite filtered quasi-isomorphisms on the bounded homotopy category. -/
@[stacks 05S6 "finite filtered bounded quasi-isomorphism"]
abbrev QuasiIso : MorphismProperty (HomotopyCategory.Bounded (FilteredObject.Finite C ℤᵒᵖ)) :=
  (FilteredObject.Finite.Homotopy.quasiIso C).inverseImage (HomotopyCategory.bounded (FilteredObject.Finite C ℤᵒᵖ)).ι

/-- Finite filtered acyclic complexes on the bounded homotopy category. -/
@[stacks 05S6 "finite filtered bounded acyclic complex"]
abbrev Acyclic : ObjectProperty (HomotopyCategory.Bounded (FilteredObject.Finite C ℤᵒᵖ)) :=
  (FilteredObject.Finite.Homotopy.acyclic C).inverseImage (HomotopyCategory.bounded (FilteredObject.Finite C ℤᵒᵖ)).ι

end Bounded

end Restriction

section Triangulated

variable (C : Type u) [Category.{v} C] [Abelian C]

end Triangulated

end FiniteDerived

end FilteredObject

end CategoryTheory
