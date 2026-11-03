/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.Topology.Category.TopCat.DiagramOpens.SimplicialMap
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Constant

/-!
# Augmentation pushforward of abelian sheaves

The composite abelian direct image `a_*` along an augmentation `a : Y ⟶ constSpace X`,
and its right derived functors `R^n a_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor TopCat

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

variable [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
variable [HasSheafify (zariskiTopology (constSpace X)) AddCommGrpCat.{u}]
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

variable [HasInjectiveResolutions (Sheaf (zariskiTopology Y) AddCommGrpCat.{u})]

end CategoryTheory.SimplicialObject
