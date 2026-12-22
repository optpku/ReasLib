/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Forward

/-!
# Construction of the explicit categorical-pullback reindexing comparison

For a specified cleavage on the right leg, this module constructs the
objectwise comparison between pullback-fiber reindexing followed by right
strictification and the opposite order. It owns the concrete cartesian
composites, ambient comparison, and objectwise fiber isomorphism. Naturality,
conjugation, and coherence are layered above this construction.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace Limits.CategoricalPullback.Reindex.explicit

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The common base arrow of the two cartesian composites used to compare pullback-fiber
reindexing with right-leg reindexing. -/
noncomputable def comparisonBaseMap
    (u : C ⥤ D) (p : S ⥤ D) {U V : C} (a : V ⟶ U)
    (X : (π₁ u p).Fiber U) :
    u.obj V ⟶ p.obj X.1.snd :=
  u.map a ≫ (Fiber.forward.iso u p X).hom

/-- First strictify the right component and then reindex it along the image base arrow. -/
noncomputable def comparisonTarget
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U) (X : (π₁ u p).Fiber U) :
    p.Fiber (u.obj V) :=
  χ.reindexObj (u.map a) (Fiber.forward.strict u p χ X)

/-- The cartesian composite from the target presentation of the reindexing comparison to the
original right component. -/
noncomputable def comparisonTargetCartesian
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage)
    {U V : C} (a : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (comparisonTarget u p χ a X).1 ⟶ X.1.snd :=
  χ.cartesianHom (u.map a) (Fiber.forward.strict u p χ X) ≫
    Fiber.forward.cartesian u p χ X

end Limits.CategoricalPullback.Reindex.explicit

end CategoryTheory
