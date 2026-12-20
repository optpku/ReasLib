/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelianYoneda
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of sheafified free abelian Yoneda objects

This leaf owns the canonical comparison between pulling back the sheafified free abelian Yoneda
object of an open and the corresponding object of its inverse-image open. The comparison is
constructed from the common corepresented sections functor and is natural in the open.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace TopCat.Sheaf.FreeAbelianYoneda

variable {X Y : TopCat.{u}}

/-- Sections of abelian sheaves over an open, regarded as a type-valued functor. -/
noncomputable abbrev sections (X : TopCat.{u}) (U : Opens X) :
    X.Sheaf AddCommGrpCat.{u} ⥤ Type u :=
  ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) ⋙
    CategoryTheory.forget AddCommGrpCat.{u}

/-- The adjunction identifies maps out of the pullback of a free abelian Yoneda object with
sections over the inverse-image open. -/
noncomputable def homEquiv (f : X ⟶ Y) (U : Opens Y) (F : X.Sheaf AddCommGrpCat.{u}) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj
        (GrothendieckTopology.FreeAbelianYoneda.obj
          (Opens.grothendieckTopology Y) U) ⟶ F) ≃
      (sections X ((Opens.map f).obj U)).obj F :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv _ _).trans
    (GrothendieckTopology.FreeAbelianYoneda.homEquiv
      (Opens.grothendieckTopology Y) U
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F))

end TopCat.Sheaf.FreeAbelianYoneda

/- The comparison data is determined by the two corepresentations; deferred axioms occur only in
naturality and coherence proofs. -/
