/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.BaseChange

/-!
# Base change of an invariant pre-relation

This chapter-facing module exposes the canonical base-change API to existing
chapter consumers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U X X' : Over B}
variable (P : PreRelation U) {φ : U ⟶ X} (hφ : P.IsInvariantHom φ) (f : X' ⟶ X)

variable [Mono P.hom]

variable (hP : P.IsPreEquivalence)

variable [IsEquivalenceRelation P.t P.s]

end AlgebraicGeometry.AlgebraicSpace.PreRelation
