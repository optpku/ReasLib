/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Section
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.ResidueField
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Residue fields at the identity of a group scheme

This file records point and residue-field identities for multiplication and the unit section of
a group object in schemes over a base.
-/

@[expose] public section

open CategoryTheory Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Pullback

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GroupTangent

/-- The structure morphism of a group scheme induces a bijection on residue fields at the value
of the identity section over a base point. -/
theorem unit_residueFieldMap_bijective
    {S : Scheme.{u}} (G : Over S) [GrpObj G] (s : S) :
    Function.Bijective (G.hom.residueFieldMap (η[G].left s)).hom := by
  -- Specialize the split-morphism residue-field lemma to the identity section of the group
  -- object over `S`.
  exact AlgebraicGeometry.Scheme.Hom.residueFieldMap_bijective_of_section
    (e := η[G].left) (f := G.hom) (hsec := Over.w η[G]) (y := s)

/-- Multiplication sends the pair of identity points to the identity point. -/
theorem mul_unitPair {S : Scheme.{u}} (G : Over S) [GrpObj G] (s : S) :
    μ[G].left ((lift η[G] η[G]).left s) = η[G].left s := by
  -- Multiplying by the unit in the second factor is the identity morphism.
  have hmul : lift η[G] η[G] ≫ μ[G] = η[G] := by
    simpa using
      (CategoryTheory.MonObj.lift_comp_one_right
        (B := G) (f := η[G]) (g := 𝟙 (𝟙_ (Over S))))
  have hmul_left : (lift η[G] η[G]).left ≫ μ[G].left = η[G].left := by
    simpa using congrArg Over.Hom.left hmul
  exact congrArg (fun f : S ⟶ G.left ↦ f s) hmul_left

end AlgebraicGeometry.Scheme.GroupTangent
