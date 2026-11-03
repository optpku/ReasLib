/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.Number
public import stacks_project.Chap72.Definition_72_18_3_Twist

/-!
# Compatibility checks for algebraic-space intersection numbers

The reusable intersection-number API is owned by the canonical ReasLib module.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Intersection

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable {k : Type u} [Field k]
variable {X Z : AlgebraicSpace (Spec (CommRingCat.of k))}
variable (i : Z ⟶ X) [IsClosedImmersion i] 
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Z] {d : ℕ}

end AlgebraicGeometry.AlgebraicSpace.Modules.Intersection
