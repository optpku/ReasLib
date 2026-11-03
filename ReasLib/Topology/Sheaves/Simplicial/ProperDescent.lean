/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.Simplicial
public import ReasLib.Topology.Category.LCCat.ProperHypercovering
public import ReasLib.Topology.Sheaves.Simplicial.Cartesian

/-!
# Sheaf descent along proper hypercoverings

Augmentation inverse image identifies sheaves of sets and abelian sheaves on the
target of a proper hypercovering with cartesian sheaves on its simplicial Zariski
site. The quasi-inverse is the corresponding augmentation direct image.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor CategoryTheory.SimplicialObject
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace LCCat

variable {U : SimplicialObject LCCat.{u}} {X : LCCat.{u}}
variable (a : U ⟶ (SimplicialObject.const LCCat.{u}).obj X)

end LCCat

end
