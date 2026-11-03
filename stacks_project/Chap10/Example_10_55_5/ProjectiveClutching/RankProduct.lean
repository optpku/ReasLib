/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.AbstractRankProduct

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: the free rank-one finite-projective module over the
equal-endpoint ring. -/
abbrev equalEndpointProjectiveFreeModule : ModuleCat.FiniteProjective.{u, u} R :=
  ⟨ModuleCat.of R R, ⟨inferInstance, inferInstance⟩⟩

/-- Helper for Chap10 Example 10 55 5: the `K₀` class of the free rank-one projective module. -/
abbrev equalEndpointProjectiveFreeClass : ModuleCat.K0.projective.{u, u} R :=
  ModuleCat.K0.projectiveOf.{u, u} R (equalEndpointProjectiveFreeModule k)

/-- Helper for Chap10 Example 10 55 5: the free rank-one class gives an integer-rank section. -/
noncomputable def equalEndpointProjectiveRankSection :
    ℤ →+ ModuleCat.K0.projective.{u, u} R :=
  zmultiplesHom _ (equalEndpointProjectiveFreeClass k)

/-- Helper for Chap10 Example 10 55 5: the projective rank section is concretely integer
multiplication by the free rank-one class. -/
theorem equalEndpointProjectiveRankSection_apply (n : ℤ) :
    equalEndpointProjectiveRankSection k n =
      n • equalEndpointProjectiveFreeClass k := by
  -- Unfold the `ℤ`-generated homomorphism once so later proofs can rewrite through a named
  -- normal form instead of reopening the section definition.
  rfl

end
