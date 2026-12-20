/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Sheafify

/-!
# Separation and sheafification for type-valued presheaves

The site-theoretic predicate `Presieve.IsSeparated` and the canonical sheafification functor are
the primitive notions here.  The concrete criteria are exposed as small bridges for topological
spaces, without introducing a parallel sheafification API.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open TopCat.Presheaf.Sheafify

universe u

noncomputable section

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

/-- The map from sections of a type-valued sheafification over `U` to their values in the
original stalks. -/
def sheafifySectionToStalks (F : X.Presheaf (Type u)) (U : Opens X) :
    F.sheafify.presheaf.obj (op U) ⟶ ∀ x : U, F.stalk x.1 :=
  ↾fun s (x : U) ↦ F.stalkToFiber x.1 (F.sheafify.presheaf.germ U x.1 x.2 s)

/-- The map taking a section of the presheaf of stalk families to its germs at points of `U`. -/
def stalkSectionsToStalks (F : X.Presheaf (Type u)) (U : Opens X) :
    (X.presheafToTypes fun x ↦ F.stalk x).obj (op U) ⟶
      ∀ x : U, (X.presheafToTypes fun y ↦ F.stalk y).stalk x.1 :=
  ↾fun s (x : U) ↦ (X.presheafToTypes fun y ↦ F.stalk y).germ U x.1 x.2 s

/-- The product over `x ∈ U` of the stalk maps induced by the canonical map from `F` to the
presheaf of its stalk families. -/
def stalksToStalkSectionStalks (F : X.Presheaf (Type u)) (U : Opens X) :
    (∀ x : U, F.stalk x.1) ⟶
      ∀ x : U, (X.presheafToTypes fun y ↦ F.stalk y).stalk x.1 :=
  ↾fun s (x : U) ↦
    ((stalkFunctor (Type u) x.1).map
      (F.toSheafify ≫
        subpresheafToTypes.subtype (isLocallyGerm F).toPrelocalPredicate)) (s x)

section

variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]
variable {F G : X.Presheaf (Type u)} (φ : F ⟶ G)

end

end TopCat.Presheaf
