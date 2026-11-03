/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Simplicial.StageCohomology
public import ReasLib.Topology.Category.LCCat.Simplicial
public import ReasLib.Topology.Category.LCCat.ProperHypercovering
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FiniteAbutment

/-!
# The cohomological spectral sequence of a proper hypercovering

Degreewise pullback cohomology forms the first page of a coefficient-functorial
spectral sequence finitely abutting to cohomology of the augmented space.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.SimplicialObject
open scoped Simplicial

noncomputable section

universe u v

namespace LCCat

variable {U : SimplicialObject LCCat.{u}} {X : LCCat.{u}}
variable (a : U ⟶ (SimplicialObject.const LCCat.{u}).obj X)
variable [HasSheafify (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u}]
variable [HasExt.{v} (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u})]
variable [∀ n : ℕ, HasSheafify
    (Opens.grothendieckTopology ((forgetToTop.obj U).obj (op ⦋n⦌))) AddCommGrpCat.{u}]
variable [∀ n : ℕ, HasExt.{v}
    (Sheaf (Opens.grothendieckTopology ((forgetToTop.obj U).obj (op ⦋n⦌))) AddCommGrpCat.{u})]

end LCCat
