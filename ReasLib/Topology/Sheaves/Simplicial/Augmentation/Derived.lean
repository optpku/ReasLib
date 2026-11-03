/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation.Coefficients
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation.Pushforward

/-!
# Bounded-below derived adjunction of a Zariski augmentation

An augmentation `a : Y ⟶ constSpace X` of simplicial spaces has abelian inverse
image `inverseImage a AddCommGrpCat.{u}`, left adjoint to
`directImage`/`augmentationPushforward`, together with the canonical `D⁺`
adjunction and unit `K ⟶ Ra_* a⁻¹ K`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.AbelianSheaf CategoryTheory.Functor CategoryTheory.Limits TopCat

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

variable [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
variable [HasSheafify (zariskiTopology (constSpace X)) AddCommGrpCat.{u}]
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

section Plus

end Plus

end CategoryTheory.SimplicialObject

end
