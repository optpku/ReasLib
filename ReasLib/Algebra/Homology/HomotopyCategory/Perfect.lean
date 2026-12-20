/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect homotopy category

The homotopy category `K_perf(R)` of bounded complexes of finite projective left `R`-modules,
together with the fully faithful functor into `D(R)` whose essential image is the perfect objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ComplexShape

universe u

namespace HomotopyCategory

variable (R : Type u) [Ring R]

/-- Homotopy-category objects whose underlying cochain complex is bounded and termwise finite
projective. -/
@[stacks 03TH]
protected def perfect : ObjectProperty (HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :=
  fun K ↦ CochainComplex.IsBoundedFiniteProjective K.as

/-- The homotopy category of bounded complexes of finite projective left `R`-modules. -/
@[stacks 03TH]
abbrev Perfect := (HomotopyCategory.perfect R).FullSubcategory

namespace Perfect

/-- The inclusion of the perfect homotopy category into the ambient homotopy category. -/
abbrev ι : Perfect R ⥤ HomotopyCategory (ModuleCat.{u} R) (up ℤ) :=
  (HomotopyCategory.perfect R).ι

/-- The homotopy class of a bounded finite-projective cochain complex, as an object of the
perfect homotopy category. -/
def ofComplex (L : CochainComplex (ModuleCat.{u} R) ℤ)
    [hL : CochainComplex.IsBoundedFiniteProjective L] : Perfect R :=
  ⟨(HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj L, hL⟩

/-- The canonical functor from the perfect homotopy category to the derived category. -/
@[stacks 03TH]
def toDerived : Perfect R ⥤ DerivedCategory (ModuleCat.{u} R) :=
  ι R ⋙ DerivedCategory.Qh

end Perfect

end HomotopyCategory
