/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Imports for sheaf cohomology and local rings

This module re-exports the structure sheaf on the prime spectrum of a commutative ring and the
definitions for local rings. It also re-exports site sheaf cohomology, Ext in Grothendieck
abelian categories, and the infrastructure for abelian sheaves and sheafification on
topological spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology

end TopCat.Sheaf.Cohomology
