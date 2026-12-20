/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Localizing
public import ReasLib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Full Faithfulness Detected on Compact Generators

The criteria in this module separate the ingredients of the standard derived-category
devissage argument.  Shifted Hom bijectivity is tested on compact generators, while detection
of isomorphisms and localizing generation are independent explicit hypotheses.
-/

open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe w vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasShift C ℤ] [HasShift D ℤ]

/-- A functor is fully faithful on all shifted Homs between a family of objects when its
canonical `ShiftedHom.map` is bijective for every pair in the family and every integer shift. -/
@[stacks 09R9 "shifted Hom bijectivity on generators"]
def IsFullyFaithfulOnShifts {I : Type w} (F : C ⥤ D) [F.CommShift ℤ]
    (E : I → C) : Prop :=
  ∀ (i j : I) (n : ℤ),
    Function.Bijective
      (fun f : E i ⟶ (shiftFunctor C n).obj (E j) ↦ ShiftedHom.map f F)

/-- A functor preserves every self-Ext group of an object when its canonical map on each
integer-shifted self Hom is bijective. -/
@[stacks 09R9 "self-Ext bijectivity"]
def IsFullyFaithfulOnSelfShifts (F : C ⥤ D) [F.CommShift ℤ] (E : C) : Prop :=
  ∀ n : ℤ,
    Function.Bijective
      (fun f : E ⟶ (shiftFunctor C n).obj E ↦ ShiftedHom.map f F)

/-- The smallness bounds needed by the compact-generator full-faithfulness criterion.

This bundles the universe bookkeeping that is orthogonal to the mathematical hypotheses.  The
raw `UnivLE` parameters remain available on the low-level criteria below, while downstream
applications can depend on this single named owner. -/
@[stacks 09R9 "universe bounds for compact-generator full faithfulness"]
class CompactGeneratorBounds (C : Type uC) (D : Type uD)
    [Category.{vC} C] [Category.{vD} D] : Prop where
  source : UnivLE.{max uC vC, vC}
  target : UnivLE.{max uC vC, vD}

/-- Construct compact-generator bounds from the underlying universe inequalities. -/
@[stacks 09R9 "compact-generator universe-bound constructor"]
instance compactGeneratorBounds_of_univLE
    [UnivLE.{max uC vC, vC}] [UnivLE.{max uC vC, vD}] :
    CompactGeneratorBounds C D :=
  ⟨inferInstance, inferInstance⟩

namespace FullyFaithful

variable [HasZeroObject C] [HasZeroObject D]
variable [Preadditive C] [Preadditive D]
variable [UnivLE.{max uC vC, vC}] [UnivLE.{max uC vC, vD}]
variable [∀ n : ℤ, (shiftFunctor C n).Additive]
variable [∀ n : ℤ, (shiftFunctor D n).Additive]
variable [Pretriangulated C] [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated]

end FullyFaithful

namespace FullyFaithful

variable [HasZeroObject C] [HasZeroObject D]
variable [Preadditive C] [Preadditive D]
variable [∀ n : ℤ, (shiftFunctor C n).Additive]
variable [∀ n : ℤ, (shiftFunctor D n).Additive]
variable [Pretriangulated C] [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated]

end FullyFaithful

end CategoryTheory.Functor
