/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Category

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Naturality
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functorial Exact Windows of Cohomological Delta Functors

For a fixed degree, exact windows form a functor on the category of short
exact complexes and vary functorially with the cohomological delta functor.
-/

open CategoryTheory.ComposableArrows

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.exactWindow

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- Identity morphisms in the short-exact full subcategory induce identity
maps of exact windows. -/
theorem map_id_hom (F : CohomologicalDeltaFunctor A B) (n : ℕ)
    (S : (ShortComplex.shortExact A).FullSubcategory) :
    map F S.property S.property (InducedCategory.Hom.hom (𝟙 S)) n =
      𝟙 (F.exactWindow S.property n) := by
  apply hom_ext₅
  · exact (F.F n).obj.map_id _
  · exact (F.F n).obj.map_id _
  · exact (F.F n).obj.map_id _
  · exact (F.F (n + 1)).obj.map_id _
  · exact (F.F (n + 1)).obj.map_id _
  · exact (F.F (n + 1)).obj.map_id _

/-- Composition in the short-exact full subcategory is preserved by
exact-window maps. -/
theorem map_comp_hom (F : CohomologicalDeltaFunctor A B) (n : ℕ)
    {S T U : (ShortComplex.shortExact A).FullSubcategory}
    (φ : S ⟶ T) (ψ : T ⟶ U) :
    map F S.property U.property (φ ≫ ψ).hom n =
      map F S.property T.property φ.hom n ≫
        map F T.property U.property ψ.hom n := by
  apply hom_ext₅
  · exact (F.F n).obj.map_comp _ _
  · exact (F.F n).obj.map_comp _ _
  · exact (F.F n).obj.map_comp _ _
  · exact (F.F (n + 1)).obj.map_comp _ _
  · exact (F.F (n + 1)).obj.map_comp _ _
  · exact (F.F (n + 1)).obj.map_comp _ _

/-- For a fixed cohomological delta functor and degree, exact windows are
functorial in short exact complexes. -/
@[stacks 010R "functor of exact windows on short exact complexes"]
noncomputable def functor (F : CohomologicalDeltaFunctor A B) (n : ℕ) :
    (ShortComplex.shortExact A).FullSubcategory ⥤ ComposableArrows B 5 where
  obj S := F.exactWindow S.property n
  map := fun {S T} φ ↦ map F S.property T.property φ.hom n
  map_id := map_id_hom F n
  map_comp := map_comp_hom F n

/-- The object value of the exact-window functor is the pointwise exact
window. -/
@[simp]
theorem functor_obj (F : CohomologicalDeltaFunctor A B) (n : ℕ)
    (S : (ShortComplex.shortExact A).FullSubcategory) :
    (functor F n).obj S = F.exactWindow S.property n := rfl

/-- The map of the exact-window functor is the pointwise naturality map. -/
@[simp]
theorem functor_map (F : CohomologicalDeltaFunctor A B) (n : ℕ)
    {S T : (ShortComplex.shortExact A).FullSubcategory} (f : S ⟶ T) :
    (functor F n).map f = map F S.property T.property f.hom n := rfl

/-- The low-degree exact-window functor of a cohomological delta functor. -/
abbrev lowDegreeFunctor (F : CohomologicalDeltaFunctor A B) :
    (ShortComplex.shortExact A).FullSubcategory ⥤ ComposableArrows B 5 :=
  functor F 0

end CategoryTheory.CohomologicalDeltaFunctor.exactWindow
