/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
-/

import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

set_option autoImplicit false

open CategoryTheory
open scoped ContinuousMap

universe u v

namespace DifferentialGeometry.Topology

theorem pathConnectedSpace_of_homotopyEquiv
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] (e : A ≃ₕ B) : PathConnectedSpace B := by
  constructor
  · exact ⟨e (Classical.choice (inferInstance : Nonempty A))⟩
  · intro y₀ y₁
    obtain ⟨H⟩ := e.right_inv
    have h₀ : Joined y₀ (e (e.symm y₀)) := ⟨(H.evalAt y₀).symm⟩
    have hmid : Joined (e (e.symm y₀)) (e (e.symm y₁)) :=
      (PathConnectedSpace.joined (e.symm y₀) (e.symm y₁)).map e.continuous
    have h₁ : Joined (e (e.symm y₁)) y₁ := ⟨H.evalAt y₁⟩
    exact h₀.trans (hmid.trans h₁)

theorem fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) (y : Y) (h : e x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq e.toFun h) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  have hmap : Function.Bijective (FundamentalGroup.map e.toFun x) := by
    have h := E.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)
    constructor
    · intro p q hpq
      exact End.ext (h.1 (congrArg End.asHom hpq))
    · intro q
      obtain ⟨p, hp⟩ := h.2 q.asHom
      exact ⟨End.of p, End.ext hp⟩
  have hconj : Function.Bijective
      (eqToIso (congrArg FundamentalGroupoid.mk h)).conj.toMonoidHom :=
    (eqToIso (congrArg FundamentalGroupoid.mk h)).conj.bijective
  exact hconj.comp hmap

noncomputable def fundamentalGroupMulEquivOfHomotopyEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) (y : Y) (h : e x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq e.toFun h)
    (fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e x y h)

theorem fundamentalGroupMulEquivOfHomotopyEquiv_toMonoidHom
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) (y : Y) (h : e x = y) :
    (↑(fundamentalGroupMulEquivOfHomotopyEquiv e x y h) :
      FundamentalGroup X x →* FundamentalGroup Y y) =
        FundamentalGroup.mapOfEq e.toFun h := by
  rfl

theorem bijective_fundamentalGroupMap_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (e : C(X, Y)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (e : C(X, Y))
    (rfl : e x = e x)) at h
  have heq : FundamentalGroup.mapOfEq (e : C(X, Y)) (rfl : e x = e x) =
      FundamentalGroup.map (e : C(X, Y)) x := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [heq] at h

end DifferentialGeometry.Topology
