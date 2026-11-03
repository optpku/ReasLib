/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
public import stacks_project.Chap66.Definition_66_29_1_QCoh
public import stacks_project.Chap66.Definition_66_29_1_RingedSite
public import stacks_project.Chap75.Definition_75_5_1_DerivedQCoh

/-!
# Pseudo-coherent derived modules on algebraic spaces

Typed compatibility checks for the pseudo-coherence predicates and their cohomology results.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

