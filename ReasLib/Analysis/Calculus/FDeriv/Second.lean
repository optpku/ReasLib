/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Tactic.NormNum

/-!
# Second Fréchet derivatives

A second Fréchet derivative within a set is witnessed by a first-derivative
map on a neighborhood contained in the set. The derivative of this map at the
base point is a continuous linear map with values in continuous linear maps.

Global `C²` regularity gives such data on the whole space. Local `C²`
regularity gives a first derivative near the point and a derivative of the
first-derivative map at the point. Evaluating the second iterated derivative
in two directions amounts to fixing the second direction in the first
derivative and differentiating the resulting map in the first direction.
-/

@[expose] public section

universe u v w

open scoped Topology

section

variable
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {H : Type v} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {K : Type w} [NormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- A bounded operator `T''` is a second Fréchet derivative of `T` at `x` within `C` if
it is the derivative at `x` of a first-derivative map on some neighborhood of `x` contained in
`C`. Both derivatives are taken within that neighborhood. -/
def HasSecondFrechetDerivWithinAt
    (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    {H : Type v} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {K : Type w} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (T : H → K) (C : Set H) (x : H) (T'' : H →L[𝕜] H →L[𝕜] K) : Prop :=
  ∃ U : Set H, U ∈ 𝓝 x ∧ U ⊆ C ∧
    ∃ T' : H → H →L[𝕜] K,
      (∀ y ∈ U, HasFDerivWithinAt T (T' y) U y) ∧
      HasFDerivWithinAt T' T'' U x

/-- Unfolding `HasSecondFrechetDerivWithinAt` amounts to the existence of a neighborhood of `x`
contained in `C` together with a first-derivative map for `T` on that neighborhood whose
derivative at `x` is `T''`. -/
theorem HasSecondFrechetDerivWithinAt.iff_exists_nhds
    {T : H → K} {C : Set H} {x : H} {T'' : H →L[𝕜] H →L[𝕜] K} :
    HasSecondFrechetDerivWithinAt 𝕜 T C x T'' ↔
      ∃ U : Set H, U ∈ 𝓝 x ∧ U ⊆ C ∧
        ∃ T' : H → H →L[𝕜] K,
          (∀ y ∈ U, HasFDerivWithinAt T (T' y) U y) ∧
          HasFDerivWithinAt T' T'' U x :=
  Iff.rfl

/-- Being twice Fréchet differentiable at `x` within `C` means admitting some second Fréchet
derivative there. -/
def TwiceFrechetDifferentiableWithinAt
    (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    {H : Type v} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {K : Type w} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (T : H → K) (C : Set H) (x : H) : Prop :=
  ∃ T'' : H →L[𝕜] H →L[𝕜] K, HasSecondFrechetDerivWithinAt 𝕜 T C x T''

/-- Existence of a second Fréchet derivative is exactly twice Fréchet differentiability. -/
theorem TwiceFrechetDifferentiableWithinAt.iff_exists
    {T : H → K} {C : Set H} {x : H} :
    TwiceFrechetDifferentiableWithinAt 𝕜 T C x ↔
      ∃ T'' : H →L[𝕜] H →L[𝕜] K, HasSecondFrechetDerivWithinAt 𝕜 T C x T'' :=
  Iff.rfl

/-- A global `C²` map is twice Fréchet differentiable at every point within the whole space. -/
theorem ContDiff.twiceFrechetDifferentiableWithinAt_univ
    {T : H → K} (hT : ContDiff 𝕜 2 T) (x : H) :
    TwiceFrechetDifferentiableWithinAt 𝕜 T Set.univ x := by
  have hSucc : ContDiff 𝕜 (1 + 1) T := by
    simpa only [one_add_one_eq_two] using hT
  obtain ⟨hDiff, _, hFDeriv⟩ := (contDiff_succ_iff_fderiv (n := 1)).1 hSucc
  have hDiffFDeriv : Differentiable 𝕜 (fderiv 𝕜 T) := hFDeriv.differentiable_one
  refine ⟨fderiv 𝕜 (fderiv 𝕜 T) x, Set.univ, by simp, by simp, fderiv 𝕜 T, ?_, ?_⟩
  · intro y hy
    exact (hDiff y).hasFDerivAt.hasFDerivWithinAt
  · exact (hDiffFDeriv x).hasFDerivAt.hasFDerivWithinAt

end

/-- A map that is `C²` at `x` has a Fréchet derivative throughout a neighborhood of `x`,
and its Fréchet derivative map is itself differentiable at `x`. -/
theorem ContDiffAt.hasSecondFDerivData
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : E → F} {x : E} (hJ : ContDiffAt ℝ 2 J x) :
    (∀ᶠ y in 𝓝 x, HasFDerivAt J (fderiv ℝ J y) y) ∧
      HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) x) x := by
  have hJevent : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 J y :=
    hJ.eventually (by norm_num)
  have hJ₁ : ∀ᶠ y in 𝓝 x, HasFDerivAt J (fderiv ℝ J y) y := by
    filter_upwards [hJevent] with y hy
    exact (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hJfderiv : ContDiffAt ℝ 1 (fderiv ℝ J) x :=
    (show ContDiffAt ℝ (1 + 1) J x by simpa only [one_add_one_eq_two] using hJ).fderiv_right_succ
  exact ⟨hJ₁, hJfderiv.differentiableAt_one.hasFDerivAt⟩

/-- For a real-valued function on a real inner product space, being `C²` at `f` gives
Fréchet differentiability near `f` and differentiability of the derivative map at `f`. -/
theorem hasSecondDerivativeData_of_contDiffAt
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H → ℝ) (f : H) (hJ : ContDiffAt ℝ 2 J f) :
    (∀ᶠ y in 𝓝 f, HasFDerivAt J (fderiv ℝ J y) y) ∧
      HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) f) f :=
  hJ.hasSecondFDerivData

namespace ReasLib

/-- If `ξ` is `C²` at `x`, its second Fréchet derivative in directions `m 0` and `m 1`
is the derivative at `x` in direction `m 0` of the first derivative evaluated at `m 1`. -/
theorem iteratedFDeriv_two_apply_eq_fderiv_apply
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ξ : E → F} {x : E} (hξ : ContDiffAt 𝕜 2 ξ x) (m : Fin 2 → E) :
    iteratedFDeriv 𝕜 2 ξ x m = fderiv 𝕜 (fun y ↦ fderiv 𝕜 ξ y (m 1)) x (m 0) := by
  have hSucc : ContDiffAt 𝕜 (1 + 1) ξ x := by
    simpa only [one_add_one_eq_two] using hξ
  have hξ' : ContDiffAt 𝕜 1 (fderiv 𝕜 ξ) x := hSucc.fderiv_right_succ
  have hξfderiv : HasFDerivAt (fderiv 𝕜 ξ) (fderiv 𝕜 (fderiv 𝕜 ξ) x) x :=
    hξ'.differentiableAt_one.hasFDerivAt
  have hfd : HasFDerivAt (fun y ↦ fderiv 𝕜 ξ y (m 1))
      ((fderiv 𝕜 (fderiv 𝕜 ξ) x).flip (m 1)) x := by
    simpa using hξfderiv.clm_apply (hasFDerivAt_const (m 1) x)
  rw [hfd.fderiv]
  exact iteratedFDeriv_two_apply ξ x m

end ReasLib
