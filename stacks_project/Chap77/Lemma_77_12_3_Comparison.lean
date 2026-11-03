/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import stacks_project.Chap75.Lemma_75_26_4_Pullback
public import stacks_project.Chap75.Lemma_75_3_1_Pushforward
public import stacks_project.Chap75.Lemma_75_10_3_Composition

/-! # Compatibility of formal-system comparisons with their canonical owners -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Modules.ProperFlatFormalSystem

end Modules.ProperFlatFormalSystem
end AlgebraicGeometry.AlgebraicSpace
