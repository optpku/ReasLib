/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Pushout
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Left
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived scalar extension around a pushout square

This file owns the natural comparison between the two derived scalar routes around a pushout
square.  The comparison is constructed from the module-level pushout isomorphism and the
universal property of the total left derived functor.  The tensor-product namespace specializes
the generic construction to the square with target `R' \otimes_R A`.

The facade is universe-aligned: all four rings and the module carriers live in the same universe.
The underlying module-level pushout comparison remains universe-polymorphic.

@stack 065Z
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape
open scoped TensorProduct DerivedTensorWithAlgebra

universe u

namespace CategoryTheory.ModuleCat.Pushout.DerivedExtension

variable {R A R' A' : Type u}
variable [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
variable [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
variable [IsScalarTower R A A'] [IsScalarTower R R' A']
variable [Algebra.IsPushout R R' A A']

/-- The universe-aligned module category used by this convenience facade. -/
@[stacks 065Z "aligned module category for derived pushout base change"]
abbrev AlignedModule (S : Type u) [CommRing S] := ModuleCat.{u, u} S

/-- The standard derived category of an aligned module category. -/
@[stacks 065Z "aligned derived category for pushout base change"]
abbrev AlignedDerived (S : Type u) [CommRing S] :=
  DerivedCategory.{u + 1, u, u + 1} (AlignedModule S)

/-- The homotopy category used to construct the aligned derived comparison. -/
@[stacks 065Z "aligned homotopy category for pushout base change"]
abbrev AlignedHomotopy (S : Type u) [CommRing S] :=
  HomotopyCategory (AlignedModule S) (up ℤ)

/-- Extension along the upper edge `A → A'` of a pushout square. -/
@[stacks 065Z "extension along the target edge of a pushout square"]
abbrev extendTarget : AlignedModule A ⥤ AlignedModule A' :=
  ModuleCat.extendScalars.{u, u, u} (algebraMap A A')

/-- Restriction along the left edge `R → A` of a pushout square. -/
@[stacks 065Z "restriction along the algebra edge of a pushout square"]
abbrev restrictBase : AlignedModule A ⥤ AlignedModule R :=
  ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)

/-- Restriction along the right edge `R' → A'` of a pushout square. -/
@[stacks 065Z "restriction along the target algebra edge of a pushout square"]
abbrev restrictTarget : AlignedModule A' ⥤ AlignedModule R' :=
  ModuleCat.restrictScalars.{u, u, u} (algebraMap R' A')

/-- Extension along the lower edge `R → R'` of a pushout square. -/
@[stacks 065Z "extension along the base edge of a pushout square"]
abbrev extendBase : AlignedModule R ⥤ AlignedModule R' :=
  ModuleCat.extendScalars.{u, u, u} (algebraMap R R')

/-- The homotopy-level route through `A'`. -/
@[stacks 065Z "homotopy-level route through the target algebra"]
noncomputable abbrev algebraHomotopy : AlignedHomotopy A ⥤ AlignedDerived R' :=
  (extendTarget (A := A) (A' := A')).mapHomotopyCategory (up ℤ) ⋙
    (restrictTarget (R' := R') (A' := A')).mapHomotopyCategory (up ℤ) ⋙ (DerivedCategory.Qh : AlignedHomotopy R' ⥤ AlignedDerived R')

/-- The homotopy-level route through `R`. -/
@[stacks 065Z "homotopy-level route through the base ring"]
noncomputable abbrev baseHomotopy : AlignedHomotopy A ⥤ AlignedDerived R' :=
  (restrictBase (R := R) (A := A)).mapHomotopyCategory (up ℤ) ⋙
    (extendBase (R := R) (R' := R')).mapHomotopyCategory (up ℤ) ⋙ (DerivedCategory.Qh : AlignedHomotopy R' ⥤ AlignedDerived R')

namespace TensorProduct

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

-- Local instance justification (instance diamond): expose both canonical tensor-factor algebra
-- structures only in the tensor-product pushout facade.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

end TensorProduct

end CategoryTheory.ModuleCat.Pushout.DerivedExtension
