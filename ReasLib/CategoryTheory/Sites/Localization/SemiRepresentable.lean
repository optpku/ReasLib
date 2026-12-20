/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Family.Localization

/-!
# Semi-representable localization comparison

For `K` in `SR(C)`, sheaves on `OverSite K` are compared with objects of `Sh(C, J)` over
`sheafified J K`, the sheafification of `FormalCoproduct.toPresheaf.obj K`.  The comparison
upgrades localization lower shriek `j_!` to a functor into the slice, and identifies `j⁻¹`
and relocalization inverse image with `Over.star` and `Over.pullback`.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open FormalCoproduct (toPresheaf toPresheafObjMk)
open SemiRepresentableFamily (OverSite overIncl  overMap overMap_comp_incl forget_comp_incl)

universe w v u

noncomputable section

namespace CategoryTheory.GrothendieckTopology.SemiRepresentableLocalization

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)

/-- The sheafification of the coproduct of representable presheaves associated to a
semi-representable family. -/
def sheafified [HasWeakSheafify J (Type (max w v))] (K : FormalCoproduct.{w} C) :
    Sheaf J (Type (max w v)) :=
  (presheafToSheaf J (Type (max w v))).obj (toPresheaf.obj K)

/-- A morphism of semi-representable families induces the corresponding map of sheafified
associated presheaves. -/
def sheafifiedMap [HasWeakSheafify J (Type (max w v))]
    {K L : FormalCoproduct.{w} C} (φ : K ⟶ L) :
    sheafified J K ⟶ sheafified J L :=
  (presheafToSheaf J (Type (max w v))).map (toPresheaf.map φ)

variable (K : FormalCoproduct.{w} C)
variable [HasWeakSheafify J (Type (max w v))]

namespace comparison

end comparison

section InverseImage

variable [HasBinaryProducts (Sheaf J (Type (max w v)))]

end InverseImage

variable (L : FormalCoproduct.{w} C) (φ : K ⟶ L)

variable [HasPullbacksAlong (sheafifiedMap J φ)]

end CategoryTheory.GrothendieckTopology.SemiRepresentableLocalization
