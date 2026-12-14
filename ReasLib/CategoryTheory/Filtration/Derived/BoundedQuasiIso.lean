/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Triangulated
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded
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

namespace DecreasingFilteredObject

namespace FiniteDerived

section Restriction

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasCokernels C]
  [CategoryWithHomology (GradedObject ℤ C)]

namespace Plus

/-- Finite filtered quasi-isomorphisms on the bounded-below homotopy category. -/
@[stacks 05S6 "finite filtered bounded quasi-isomorphism"]
abbrev QuasiIso : MorphismProperty (HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category C)) :=
  (DecreasingFilteredObject.Finite.Homotopy.quasiIso C).inverseImage (HomotopyCategory.plus (DecreasingFilteredObject.Finite.category C)).ι

/-- Finite filtered acyclic complexes on the bounded-below homotopy category. -/
@[stacks 05S6 "finite filtered bounded acyclic complex"]
abbrev Acyclic : ObjectProperty (HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category C)) :=
  (DecreasingFilteredObject.Finite.Homotopy.acyclic C).inverseImage (HomotopyCategory.plus (DecreasingFilteredObject.Finite.category C)).ι

namespace QuasiIso

end QuasiIso

namespace Acyclic

end Acyclic

end Plus

namespace Minus

/-- Finite filtered quasi-isomorphisms on the bounded-above homotopy category. -/
@[stacks 05S6 "finite filtered bounded quasi-isomorphism"]
abbrev QuasiIso : MorphismProperty (HomotopyCategory.Minus (DecreasingFilteredObject.Finite.category C)) :=
  (DecreasingFilteredObject.Finite.Homotopy.quasiIso C).inverseImage (HomotopyCategory.minus (DecreasingFilteredObject.Finite.category C)).ι

/-- Finite filtered acyclic complexes on the bounded-above homotopy category. -/
@[stacks 05S6 "finite filtered bounded acyclic complex"]
abbrev Acyclic : ObjectProperty (HomotopyCategory.Minus (DecreasingFilteredObject.Finite.category C)) :=
  (DecreasingFilteredObject.Finite.Homotopy.acyclic C).inverseImage (HomotopyCategory.minus (DecreasingFilteredObject.Finite.category C)).ι

namespace QuasiIso

end QuasiIso

namespace Acyclic

end Acyclic

end Minus

namespace Bounded

/-- Finite filtered quasi-isomorphisms on the bounded homotopy category. -/
@[stacks 05S6 "finite filtered bounded quasi-isomorphism"]
abbrev QuasiIso : MorphismProperty (HomotopyCategory.Bounded (DecreasingFilteredObject.Finite.category C)) :=
  (DecreasingFilteredObject.Finite.Homotopy.quasiIso C).inverseImage (HomotopyCategory.bounded (DecreasingFilteredObject.Finite.category C)).ι

/-- Finite filtered acyclic complexes on the bounded homotopy category. -/
@[stacks 05S6 "finite filtered bounded acyclic complex"]
abbrev Acyclic : ObjectProperty (HomotopyCategory.Bounded (DecreasingFilteredObject.Finite.category C)) :=
  (DecreasingFilteredObject.Finite.Homotopy.acyclic C).inverseImage (HomotopyCategory.bounded (DecreasingFilteredObject.Finite.category C)).ι

namespace QuasiIso

end QuasiIso

namespace Acyclic

end Acyclic

end Bounded

end Restriction

section Triangulated

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Plus.Acyclic

end Plus.Acyclic

namespace Minus.Acyclic

end Minus.Acyclic

namespace Bounded.Acyclic

end Bounded.Acyclic

end Triangulated

end FiniteDerived

end DecreasingFilteredObject

end CategoryTheory
