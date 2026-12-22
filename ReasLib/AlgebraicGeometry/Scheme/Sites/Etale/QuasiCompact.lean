/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallyFiniteType
public import ReasLib.CategoryTheory.Sites.EnoughObjects

/-!
# Quasi-compact basis of the locally finite type étale slice

The quasi-compact object property and the selected étale coverings used as a basis.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

set_option backward.isDefEq.respectTransparency false in
/-- Quasi-compact objects of the locally finite type étale slice of `S`. -/
def quasiCompact (S : Scheme.{u}) : ObjectProperty (Scheme.RelativeFiniteType S) :=
  fun V ↦ CompactSpace V.left

set_option backward.isDefEq.respectTransparency false in
/-- Étale coverings of `V` whose members are quasi-compact. -/
def coveringSystem (S : Scheme.{u}) (V : Scheme.RelativeFiniteType S) :
    Set (FormalCoproduct.{u} (Over V)) :=
  {cover | ((etaleTopology S).over V).CoversTop cover.obj ∧
    ∀ i : cover.I,
      Etale (cover.obj i).hom.left ∧ CompactSpace (cover.obj i).left.left}

end AlgebraicGeometry.Scheme.Etale
