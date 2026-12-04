/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Modules
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction

/-!
# Adjunctions for fppf modules

This module brings together fppf modules and their image functors on categories
fibred in groupoids, the sheaf direct image adjunction for morphisms with small
sections, and the topos interface for internal modules and change of rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver
open CategoryTheory.Sheaf.InternalModule
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

-- Local instance justification (defeq pin): underlying module comparisons must use the canonical original-coefficient ring-sheaf composition law of the associated fppf topology.

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

namespace fppfModuleAdjunction

variable (f : X ⟶ Y) [HasSmallAssociatedTypeSections f StandardTopology.fppf]

end fppfModuleAdjunction

end AlgebraicGeometry.AlgebraicStack
