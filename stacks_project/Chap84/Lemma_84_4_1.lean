/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap84.Lemma_84_4_1_Equalizer

/-!
# Lemma 84.4.1

For a surjective proper morphism of algebraic spaces, the small étale unit of a
sheaf of sets is the equalizer of the two maps induced by the projections of
the fibre product.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)
variable (F : Sheaf (smallEtaleTopology X) (Type (u + 1)))

end AlgebraicGeometry.AlgebraicSpace
