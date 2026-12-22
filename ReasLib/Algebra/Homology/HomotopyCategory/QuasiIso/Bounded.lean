/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Naturality.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quasi-Isomorphisms in Bounded Homotopy Categories

@stack 05RW

The namespaces `HomotopyCategory.Plus`, `HomotopyCategory.Minus`, and
`HomotopyCategory.Bounded` own the denominator and acyclic object properties for the three
standard bounded homotopy categories. This leaf supplies computation, shift, saturation, and
triangulation API without introducing a derived category.
-/

open CategoryTheory.Limits CategoryTheory.MorphismProperty CategoryTheory.ObjectProperty
open ComplexShape

universe v u

namespace CategoryTheory

namespace HomotopyCategory.Plus

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Acyclic objects in `K⁺(A)`, obtained by restricting the ambient acyclic property. -/
@[stacks 05RW "bounded-below acyclic homotopy objects"]
abbrev acyclic : ObjectProperty (HomotopyCategory.Plus A) :=
  (HomotopyCategory.subcategoryAcyclic A).inverseImage (HomotopyCategory.plus A).ι

end HomotopyCategory.Plus

namespace HomotopyCategory.Minus

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Quasi-isomorphisms in `K⁻(A)`, obtained by restricting ambient homotopy
quasi-isomorphisms. -/
@[stacks 05RW "bounded-above homotopy quasi-isomorphisms"]
abbrev quasiIso : MorphismProperty (HomotopyCategory.Minus A) :=
  (HomotopyCategory.quasiIso A (up ℤ)).inverseImage (HomotopyCategory.minus A).ι

/-- Acyclic objects in `K⁻(A)`, obtained by restricting the ambient acyclic property. -/
@[stacks 05RW "bounded-above acyclic homotopy objects"]
abbrev acyclic : ObjectProperty (HomotopyCategory.Minus A) :=
  (HomotopyCategory.subcategoryAcyclic A).inverseImage (HomotopyCategory.minus A).ι

end HomotopyCategory.Minus

namespace HomotopyCategory.Bounded

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Quasi-isomorphisms in `Kᵇ(A)`, obtained by restricting ambient homotopy
quasi-isomorphisms. -/
@[stacks 05RW "bounded homotopy quasi-isomorphisms"]
abbrev quasiIso : MorphismProperty (HomotopyCategory.Bounded A) :=
  (HomotopyCategory.quasiIso A (up ℤ)).inverseImage (HomotopyCategory.bounded A).ι

/-- Acyclic objects in `Kᵇ(A)`, obtained by restricting the ambient acyclic property. -/
@[stacks 05RW "bounded acyclic homotopy objects"]
abbrev acyclic : ObjectProperty (HomotopyCategory.Bounded A) :=
  (HomotopyCategory.subcategoryAcyclic A).inverseImage (HomotopyCategory.bounded A).ι

end HomotopyCategory.Bounded

scoped notation "Qis⁺(" A:arg ")" => HomotopyCategory.Plus.quasiIso A
scoped notation "Qis⁻(" A:arg ")" => HomotopyCategory.Minus.quasiIso A
scoped notation "Qisᵇ(" A:arg ")" => HomotopyCategory.Bounded.quasiIso A
scoped notation "Ac⁺(" A:arg ")" => HomotopyCategory.Plus.acyclic A
scoped notation "Ac⁻(" A:arg ")" => HomotopyCategory.Minus.acyclic A
scoped notation "Acᵇ(" A:arg ")" => HomotopyCategory.Bounded.acyclic A

end CategoryTheory
