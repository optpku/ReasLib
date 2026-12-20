/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Comma.Over.Map
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Split

/-!
# The Cat-valued two-Yoneda presheaf

This file owns restriction on based slice-functor categories and its assembly into the
contravariant Cat-valued functor `TwoYoneda.presheaf`. The values are represented as categories
equipped with the property `IsGroupoid`, rather than by a chosen bundled inverse operation.
-/

@[expose] public section

universe v u vS uS

namespace CategoryTheory

open Opposite
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

namespace TwoYoneda

/-- Restriction `Mor_{Cat/C}(C/V, S) ⟶ Mor_{Cat/C}(C/U, S)` along `f : U ⟶ V`. Its data
are heterogeneous precomposition by the canonical slice morphism `BasedCategory.overMap f`. -/
def map (p : S ⥤ C) {U V : C} (f : U ⟶ V) :
    BasedCategory.Yoneda.hom p V ⥤ BasedCategory.Yoneda.hom p U :=
  BasedCategory.precomposition (BasedCategory.ofFunctor p) (BasedCategory.overMap f)

/- Proof strategy: rewrite `Over.map (𝟙 _)` with `Over.mapId_eq`; use based-functor
extensionality, `BasedFunctor.id_comp`, and `BasedCategory.precomposition.map.id`. -/

/- Proof strategy: rewrite `(f ≫ g).unop` and `Over.map` with `Over.mapComp_eq`; then use
`BasedFunctor.comp_assoc` and `BasedCategory.precomposition.map.comp`. -/

/- Proof strategy: unfold only `presheaf` at `U`; the goal is
`IsGroupoid (BasedCategory.Yoneda.hom p (unop U))`, supplied by the generic
`BasedFunctor.homGroupoid`. -/

end TwoYoneda

end CategoryTheory
