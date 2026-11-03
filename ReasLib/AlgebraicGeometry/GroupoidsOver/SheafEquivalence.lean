/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Equivalences of associated fppf sheaf topoi

A local equivalence of categories fibred in groupoids over the big fppf site
induces an equivalence of their associated sheaf topoi.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)

end AlgebraicGeometry.GroupoidsOver
