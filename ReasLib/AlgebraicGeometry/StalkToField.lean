/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.StructureSheaf

/-!
# Ringed-space morphisms from field-valued stalk homomorphisms

A homomorphism from the stalk of a scheme at a point to a field determines a
morphism of ringed spaces from the field's spectrum, with constant underlying map.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The constant continuous map from `Spec K` to a scheme with value `x`. -/
private def constSpecBase {X : Scheme.{u}} (x : X) (K : Type u) [Field K] :
    ((Spec (CommRingCat.of K)).toSheafedSpace : TopCat) ⟶ (X.toSheafedSpace : TopCat) :=
  TopCat.ofHom (ContinuousMap.const _ x)

/-- An open set containing `x` has full inverse image under the constant map to `x`. -/
private theorem constSpecBase_preimage_eq_top {X : Scheme.{u}} (x : X)
    {K : Type u} [Field K] {U : Opens X} (hx : x ∈ U) :
    (Opens.map (constSpecBase x K)).obj U = ⊤ := by
  ext p
  have hp : (constSpecBase x K) p = x := ContinuousMap.const_apply _ _
  simpa [hp] using hx

/-- An open set not containing `x` has empty inverse image under the constant map to `x`. -/
private theorem constSpecBase_preimage_eq_bot {X : Scheme.{u}} (x : X)
    {K : Type u} [Field K] {U : Opens X} (hx : x ∉ U) :
    (Opens.map (constSpecBase x K)).obj U = ⊥ := by
  ext p
  have hp : (constSpecBase x K) p = x := ContinuousMap.const_apply _ _
  simpa [hp] using hx

end AlgebraicGeometry.Scheme
