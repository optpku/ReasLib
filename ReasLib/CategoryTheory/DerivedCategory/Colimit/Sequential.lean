/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.CountableCoproduct
public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.Countable
public import ReasLib.CategoryTheory.Limits.Sequential
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Construction
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Sequential Colimits in Derived Categories

@stack 0949

For an abelian category with exact sequential colimits, the termwise colimit
of a sequence of cochain complexes presents the sequential homotopy colimit
of their derived images.  The cocone map, connecting morphism, presentation,
and intrinsic predicate are exposed separately.
-/

open CategoryTheory.Limits
open CategoryTheory.Limits.Sequential
open CategoryTheory.Limits.CoproductsFromFiniteFiltered
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Limits.CountableFromSequential

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.SequentialColimit

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{w} A]
variable [HasColimitsOfShape ℕ A]

variable [HasExactColimitsOfShape ℕ A]

variable (S : ℕ ⥤ CochainComplex A ℤ)

end CategoryTheory.DerivedCategory.SequentialColimit
