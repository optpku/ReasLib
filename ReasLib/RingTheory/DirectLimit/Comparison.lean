/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Chosen presentations of ring direct limits

This leaf packages the maps from the stages of a commutative-ring system to the
codomain of a chosen direct-limit equivalence.  The equivalence remains an
explicit parameter: different presentations induce different maps and scalar
actions, so none of these actions is installed globally.

@stack 05N7
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit

section ToLimit

variable {T : Type w} [CommRing T]
variable {I : Type u} [Preorder I]
variable (R : I → Type v) [∀ i, CommRing (R i)]
variable (rho : ∀ i j, i ≤ j → R i →+* R j)

/-- The map from a stage to the codomain of a chosen equivalence from the ring
direct limit. -/
@[stacks 05N7 "chosen direct-limit comparison"]
noncomputable def toLimitHom
    (e : Ring.DirectLimit R (fun i j h ↦ rho i j h) ≃+* T) (i : I) : R i →+* T :=
  e.toRingHom.comp (Ring.DirectLimit.of R (fun i j h ↦ rho i j h) i)

/-- Chosen stage maps commute with every transition map. -/
@[stacks 05N7 "chosen direct-limit comparison"]
theorem toLimitHom_comp_map
    (e : Ring.DirectLimit R (fun i j h ↦ rho i j h) ≃+* T)
    {i j : I} (h : i ≤ j) :
    (toLimitHom R rho e j).comp (rho i j h) = toLimitHom R rho e i :=
  RingHom.ext fun x => congrArg e (Ring.DirectLimit.of_f h x)

/-- A transition map and the two chosen stage maps form the expected scalar
tower over the comparison codomain. -/
@[stacks 05N7 "chosen direct-limit comparison"]
theorem toLimit_isScalarTower
    (e : Ring.DirectLimit R (fun i j h ↦ rho i j h) ≃+* T)
    {i j : I} (h : i ≤ j) :
    letI : Algebra (R i) (R j) := (rho i j h).toAlgebra
    letI : Algebra (R i) T := (toLimitHom R rho e i).toAlgebra
    letI : Algebra (R j) T := (toLimitHom R rho e j).toAlgebra
    IsScalarTower (R i) (R j) T :=
  letI : Algebra (R i) (R j) := (rho i j h).toAlgebra
  letI : Algebra (R i) T := (toLimitHom R rho e i).toAlgebra
  letI : Algebra (R j) T := (toLimitHom R rho e j).toAlgebra
  IsScalarTower.of_algebraMap_eq' (toLimitHom_comp_map R rho e h).symm

end ToLimit

namespace Comparison

variable {I : Type u} [Preorder I]
variable {R : I → Type v} [∀ i, CommRing (R i)]
variable (rho : ∀ i j, i ≤ j → R i →+* R j)

end Comparison

end Ring.DirectLimit
