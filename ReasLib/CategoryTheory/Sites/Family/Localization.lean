/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Sigma
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting

/-!
# Localization at semi-representable families

A formal coproduct determines the disjoint union of its component slice sites.
Its forgetful functor and the relocalization functors induced by morphisms are
continuous, cocontinuous, and admit selected-cover lifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/-- The slice category over a member of a semi-representable family. -/
abbrev overSlice (K : FormalCoproduct.{w} C) (i : K.I) :=
  CategoryTheory.Over (K.obj i)

/-- The disjoint union of the slice categories over a semi-representable family. -/
abbrev OverSite (K : FormalCoproduct.{w} C) :=
  Σ i : K.I, overSlice K i

/-- The inclusion of a component slice into the family localization category. -/
def overIncl (K : FormalCoproduct.{w} C) (i : K.I) :
    overSlice K i ⥤ OverSite K :=
  CategoryTheory.Sigma.incl i

/-- The family localization functor assembled from the component slice forgetful functors. -/
def forget (K : FormalCoproduct.{w} C) : OverSite K ⥤ C :=
  CategoryTheory.Sigma.desc fun i ↦ CategoryTheory.Over.forget (K.obj i)

/-- Restricting the family forgetful functor to a component recovers its slice forgetful functor. -/
def forget_comp_incl (K : FormalCoproduct.{w} C) (i : K.I) :
    overIncl K i ⋙ forget K ≅ CategoryTheory.Over.forget (K.obj i) :=
  CategoryTheory.Sigma.inclDesc (fun j ↦ CategoryTheory.Over.forget (K.obj j)) i

/-- A morphism of semi-representable families induces componentwise slice relocalization,
reindexing each source component by the morphism's index map. -/
def overMap {K L : FormalCoproduct.{w} C} (f : K ⟶ L) : OverSite K ⥤ OverSite L :=
  CategoryTheory.Sigma.desc fun i ↦ CategoryTheory.Over.map (f.φ i) ⋙ overIncl L (f.f i)

/-- Restricting family relocalization to a component recovers the corresponding slice map
followed by inclusion in the target component. -/
def overMap_comp_incl {K L : FormalCoproduct.{w} C} (f : K ⟶ L) (i : K.I) :
    overIncl K i ⋙ overMap f ≅ CategoryTheory.Over.map (f.φ i) ⋙ overIncl L (f.f i) :=
  CategoryTheory.Sigma.inclDesc
    (fun j ↦ CategoryTheory.Over.map (f.φ j) ⋙ overIncl L (f.f j)) i

/-- Selected localization covers are the families whose images under the forgetful functor
are selected covers of the original category. -/
def localizationPrecoverage (P : Precoverage C) (K : FormalCoproduct.{w} C) :
    Precoverage (OverSite K) :=
  P.comap (forget K)

end CategoryTheory.SemiRepresentableFamily
