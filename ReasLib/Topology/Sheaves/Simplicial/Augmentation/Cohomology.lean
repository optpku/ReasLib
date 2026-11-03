/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Cohomology
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation.Pullback

/-!
# Augmentation cohomology presheaf

The presheaf on `Opens X` sending `V` to the Zariski cohomology of the restriction of an
abelian sheaf to `(Y ×_X V)_Zar`, and its sheafification.
-/

-- Private declaration justification (module visibility): retain private implementation
-- names while allowing the exposed constructions to use their bodies.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor Opposite TopologicalSpace TopCat

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)
variable [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (zariskiTopology Y) AddCommGrpCat.{u})]

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

end CategoryTheory.SimplicialObject
