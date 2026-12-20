/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Spaces
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek
public import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Site

/-!
# Component inclusions of simplicial spaces

The inclusion of the open site at one degree into the diagram-open site of a
simplicial space, together with its associated sheaf functors and morphism of topoi.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

/-- The inclusion of the open site at degree `n` into the diagram-open site of a
simplicial space. -/
abbrev component (X : SimplicialObject TopCat.{u}) (n : ℕ) :
    Opens (X.obj (op ⦋n⦌)) ⥤ DiagramOpens X :=
  DiagramOpens.fiber X (op ⦋n⦌)

end CategoryTheory.SimplicialObject
