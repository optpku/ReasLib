/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Category homology with module coefficients

For a ring `B` and a presheaf `F` of `B`-modules on `C`, `moduleHomology F n`
is the `n`th left derived functor of colimit over the opposite category of `C`,
evaluated at `F`. It is a `B`-module obtained by taking degree-`n` homology after
applying colimit to a projective resolution in the category of presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

noncomputable section

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{v} C]

/-- Category homology of a `B`-module-valued presheaf, as the left-derived colimit.
This is the module-coefficient parallel of `categoryHomology`, with values in
`ModuleCat` and the colimit functor derived degree by degree. -/
abbrev moduleHomology {B : Type w} [Ring B]
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{w} B)]
    [HasProjectiveResolutions (Cᵒᵖ ⥤ ModuleCat.{w} B)]
    (F : Cᵒᵖ ⥤ ModuleCat.{w} B) (n : ℕ) : ModuleCat.{w} B :=
  ((colim : (Cᵒᵖ ⥤ ModuleCat.{w} B) ⥤ ModuleCat.{w} B).leftDerived n).obj F

end CategoryTheory.CategoryHomology
