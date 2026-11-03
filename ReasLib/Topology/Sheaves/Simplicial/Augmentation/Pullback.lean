/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.Topology.Opens.Inclusion
public import ReasLib.Topology.Category.TopCat.DiagramOpens
public import ReasLib.Topology.Category.TopCat.DiagramOpens.SimplicialMap
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Constant
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Injective
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

/-!
# Open preimage of an augmentation

The simplicial space `Y ×_X V` obtained by pulling an open of the augmented space back
along an augmentation, together with its open immersion into `Y` and restriction of
abelian sheaves to the Zariski site of the preimage.
-/

-- Private declaration justification (module visibility): retain private implementation
-- names while allowing the exposed constructions to use their bodies.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open TopCat.Opens.Subspace

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

variable [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]

end CategoryTheory.SimplicialObject
