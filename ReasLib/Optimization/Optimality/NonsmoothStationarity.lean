/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ReasLib.Analysis.Calculus.ClarkeDifferential.Convex
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stationarity for nonsmooth functions

Directional, lower Dini, and Clarke stationarity require nonnegative
directional slopes in their respective senses. Clarke stationarity is
equivalent to membership of zero in the Clarke differential. Local
minima are Dini stationary, and local extrema of locally Lipschitz
functions are Clarke stationary. The function `x ↦ min x 0` shows that
Clarke stationarity alone can hold at a point with a negative lower
Dini directional derivative.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

open Filter
open scoped ClarkeDirectionalDerivative ClarkeDifferential

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A point `x` is directionally stationary for `f` if the right directional derivative
exists in every direction at `x` and is always nonnegative. -/
def IsDirectionalStationaryPoint (f : X → ℝ) (x : X) : Prop :=
  (∀ d : X, HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d) ∧
    ∀ d : X, 0 ≤ oneSidedDirectionalDeriv f x d

/-- Directional stationarity requires existence and nonnegativity of every right directional derivative. -/
theorem isDirectionalStationaryPoint_iff {f : X → ℝ} {x : X} :
    IsDirectionalStationaryPoint f x ↔
      (∀ d : X, HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d) ∧
        ∀ d : X, 0 ≤ oneSidedDirectionalDeriv f x d := Iff.rfl

/-- Directional stationarity is equivalent to directional differentiability within the
whole space and nonnegativity of the directional derivative there in every direction. -/
theorem isDirectionalStationaryPoint_iff_within_univ
    {f : X → ℝ} {x : X} :
    IsDirectionalStationaryPoint f x ↔
      DirectionallyDifferentiableWithinAt Set.univ f ⟨x, by simp⟩ ∧
        ∀ d : X, 0 ≤ directionalDerivWithin Set.univ f ⟨x, by simp⟩ d := by
  rw [isDirectionalStationaryPoint_iff]
  constructor
  · intro h
    constructor
    · rw [directionallyDifferentiableWithinAt_univ_iff]
      intro d
      exact ⟨oneSidedDirectionalDeriv f x d, h.1 d⟩
    · intro d
      simpa [directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv] using h.2 d
  · intro h
    constructor
    · intro d
      rcases (directionallyDifferentiableWithinAt_univ_iff.mp h.1) d with ⟨f', hf'⟩
      have hf'' : oneSidedDirectionalDeriv f x d = f' := hf'.oneSidedDirectionalDeriv_eq
      simpa [hf''] using hf'
    · intro d
      simpa [directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv] using h.2 d

/-- A directional stationary point admits a one-sided directional derivative in each
direction. -/
theorem IsDirectionalStationaryPoint.hasOneSidedDirectionalDerivAt
    {f : X → ℝ} {x d : X} (h : IsDirectionalStationaryPoint f x) :
    HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d := h.1 d

/-- A directional stationary point is directionally differentiable in the
whole-space sense of `DirectionallyDifferentiableWithinAt Set.univ`. -/
theorem IsDirectionalStationaryPoint.directionallyDifferentiableWithinAt_univ
    {f : X → ℝ} {x : X} (h : IsDirectionalStationaryPoint f x) :
    DirectionallyDifferentiableWithinAt Set.univ f ⟨x, by simp⟩ :=
  (isDirectionalStationaryPoint_iff_within_univ.mp h).1

/-- Every one-sided directional derivative at a directional stationary point is nonnegative. -/
theorem IsDirectionalStationaryPoint.nonneg_oneSidedDirectionalDeriv
    {f : X → ℝ} {x d : X} (h : IsDirectionalStationaryPoint f x) :
    0 ≤ oneSidedDirectionalDeriv f x d := h.2 d

/-- Every whole-space directional derivative at a directional stationary point is
nonnegative. -/
theorem IsDirectionalStationaryPoint.nonneg_directionalDerivWithin_univ
    {f : X → ℝ} {x d : X} (h : IsDirectionalStationaryPoint f x) :
    0 ≤ directionalDerivWithin Set.univ f ⟨x, by simp⟩ d := by
  simpa [directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv] using
    h.nonneg_oneSidedDirectionalDeriv

/-- `x` is a Dini stationary point of `f` when every
lower Dini directional derivative `lowerDiniDirectionalDeriv f x d` is nonnegative. -/
def IsDiniStationaryPoint (f : X → ℝ) (x : X) : Prop :=
  ∀ d : X, 0 ≤ lowerDiniDirectionalDeriv f x d

/-- Dini stationarity is equivalent to nonnegativity of every lower Dini directional derivative. -/
theorem isDiniStationaryPoint_iff {f : X → ℝ} {x : X} :
    IsDiniStationaryPoint f x ↔ ∀ d : X, 0 ≤ lowerDiniDirectionalDeriv f x d := Iff.rfl

/-- Every lower Dini directional derivative at a Dini stationary point is nonnegative. -/
theorem IsDiniStationaryPoint.nonneg_lowerDiniDirectionalDeriv
    {f : X → ℝ} {x d : X} (h : IsDiniStationaryPoint f x) :
    0 ≤ lowerDiniDirectionalDeriv f x d := h d

/-- `x` is a Clarke stationary point of `f` when every
Clarke generalized directional derivative `fᵒ(x; d)` is nonnegative. -/
def IsClarkeStationaryPoint (f : X → ℝ) (x : X) : Prop :=
  ∀ d : X, 0 ≤ fᵒ(x; d)

/-- Clarke stationarity is equivalent to nonnegativity of every Clarke directional derivative. -/
theorem isClarkeStationaryPoint_iff {f : X → ℝ} {x : X} :
    IsClarkeStationaryPoint f x ↔
      ∀ d : X, 0 ≤ fᵒ(x; d) := Iff.rfl

/-- Every Clarke directional derivative at a Clarke stationary point is
nonnegative. -/
theorem IsClarkeStationaryPoint.nonneg_clarkeDirectionalDeriv
    {f : X → ℝ} {x d : X} (h : IsClarkeStationaryPoint f x) :
    0 ≤ fᵒ(x; d) := h d

/-- Clarke stationarity at `x` is equivalent to membership of the zero continuous linear
functional in the Clarke differential of `f` at `x`. -/
theorem isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential
    {f : X → ℝ} {x : X} :
    IsClarkeStationaryPoint f x ↔
      (0 : StrongDual ℝ X) ∈ (∂ᶜ f) x := by
  rw [isClarkeStationaryPoint_iff, mem_clarkeDifferential_iff]
  simp

/-- Along any forward ray from a local minimizer,
the positive difference quotient is eventually nonnegative. -/
private theorem eventually_nonneg_positive_differenceQuotient_of_isLocalMin
    {f : X → ℝ} {x d : X} (h_min : IsLocalMin f x) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 : EReal) ≤ (((f (x + t • d) - f x) / t : ℝ) : EReal) := by
  have h_ray_tendsto :
      Tendsto (fun t : ℝ ↦ x + t • d) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
    -- The ray map is continuous at `0`, so pulling back the local-minimum neighborhood is valid.
    have h_smul_tendsto :
        Tendsto (fun t : ℝ ↦ t • d) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((0 : ℝ) • d)) := by
      exact (tendsto_id'.2 (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).smul_const d
    simpa using tendsto_const_nhds.add h_smul_tendsto
  have h_values :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f x ≤ f (x + t • d) :=
    h_ray_tendsto h_min
  -- On positive times, nonnegative numerator and denominator force a nonnegative quotient.
  filter_upwards [h_values, self_mem_nhdsWithin] with t ht_value ht_pos
  have hquot_nonneg : 0 ≤ (f (x + t • d) - f x) / t := by
    exact div_nonneg (sub_nonneg.mpr ht_value) ht_pos.le
  exact_mod_cast hquot_nonneg

/-- Restricting a local minimizer to the forward
ray `t ↦ x + t • d` yields a local minimum on `Ici 0` at `0`. -/
private theorem isLocalMinOn_ray_Ici_of_isLocalMin
    {f : X → ℝ} {x d : X} (h_min : IsLocalMin f x) :
    IsLocalMinOn (fun t : ℝ ↦ f (x + t • d)) (Set.Ici 0) 0 := by
  let ray : ℝ → X := fun t ↦ x + t • d
  have h_ray_cont : ContinuousOn ray (Set.Ici 0) := by
    -- The ray map is affine, hence continuous on every set.
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have h_min_ray : IsLocalMin f (ray 0) := by
    -- The ray starts at `x`, so the ambient local minimum is still based at the ray origin.
    simpa [ray] using h_min
  -- Compose the ambient local minimum with the continuous ray, then restrict to forward times.
  have h_comp : (f ∘ ray) = (fun t : ℝ ↦ f (x + t • d)) := by
    funext t
    simp only [Function.comp_apply, ray]
  rw [← h_comp]
  exact h_min_ray.comp_continuousOn h_ray_cont (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))

/-- The function `x ↦ min x 0` has lower Dini
directional derivative `-1` at `0` in direction `-1`. -/
private theorem lowerDiniDirectionalDeriv_min_zero_at_zero_neg_one :
    lowerDiniDirectionalDeriv (fun x : ℝ ↦ min x 0) 0 (-1) = ((-1 : ℝ) : EReal) := by
  let q : ℝ → EReal :=
    fun t ↦ ((((min (0 + t • (-1 : ℝ)) 0) - min (0 : ℝ) 0) / t : ℝ) : EReal)
  have hq :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), q t = ((-1 : ℝ) : EReal) := by
    -- For positive `t`, the ray stays on the negative half-line, so the quotient is literally `-1`.
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hneg : -t ≤ 0 := neg_nonpos.mpr ht.le
    have hmin : min (-t) 0 = -t := min_eq_left hneg
    have hmin0 : min (0 : ℝ) 0 = 0 := by
      simp
    have hsmul : t • (-1 : ℝ) = -t := by
      ring
    have hquot :
        ((min (0 + t • (-1 : ℝ)) 0 - min (0 : ℝ) 0) / t : ℝ) = -1 := by
      calc
        ((min (0 + t • (-1 : ℝ)) 0 - min (0 : ℝ) 0) / t : ℝ)
            = ((min (-t) 0 - 0) / t : ℝ) := by
                rw [hsmul, hmin0]
                ring_nf
        _ = ((-t) / t : ℝ) := by
              rw [hmin]
              ring
        _ = (-1 : ℝ) := by
              field_simp [ht_ne]
    change ((((min (0 + t • (-1 : ℝ)) 0) - min (0 : ℝ) 0) / t : ℝ) : EReal) = ((-1 : ℝ) : EReal)
    exact_mod_cast hquot
  -- Replace the quotient by the eventual constant value and evaluate the liminf of a constant.
  calc
    lowerDiniDirectionalDeriv (fun x : ℝ ↦ min x 0) 0 (-1)
        = Filter.liminf q (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
            rfl
    _ = Filter.liminf (fun _ : ℝ ↦ ((-1 : ℝ) : EReal))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
            exact liminf_congr hq
    _ = ((-1 : ℝ) : EReal) := by
          exact liminf_const ((-1 : ℝ) : EReal)

/-- A local minimizer is Dini stationary at `x`. -/
theorem IsLocalMin.isDiniStationaryPoint
    {f : X → ℝ} {x : X}
    (h_min : IsLocalMin f x) :
    IsDiniStationaryPoint f x := by
  intro d
  -- The forward difference quotient is eventually nonnegative, so its liminf is nonnegative.
  rw [lowerDiniDirectionalDeriv_eq_liminf]
  exact
    le_liminf_of_le
      (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (u := fun t : ℝ ↦ (((f (x + t • d) - f x) / t : ℝ) : EReal))
      (a := (0 : EReal))
      isCobounded_ge_of_top
      (eventually_nonneg_positive_differenceQuotient_of_isLocalMin (d := d) h_min)

/-- A local minimizer is directionally stationary once
the canonical one-sided directional derivative exists in every direction at the minimizer. -/
theorem IsLocalMin.isDirectionalStationaryPoint
    {f : X → ℝ} {x : X}
    (h_min : IsLocalMin f x)
    (h_dir : ∀ d : X, HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d) :
    IsDirectionalStationaryPoint f x := by
  constructor
  · -- The derivative-existence half is part of the hypothesis.
    exact h_dir
  · intro d
    let ray : ℝ → ℝ := fun t ↦ f (x + t • d)
    have h_ray_min : IsLocalMinOn ray (Set.Ici 0) 0 :=
      isLocalMinOn_ray_Ici_of_isLocalMin h_min
    have hone :
        (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) (0 : ℝ) := by
      -- The forward direction belongs to the tangent cone because `0` is in the closure of `Ioi 0`.
      rw [one_mem_posTangentConeAt_iff_mem_closure]
      simp [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self, closure_Ioi]
    have h_ray_deriv :
        HasDerivWithinAt ray (oneSidedDirectionalDeriv f x d) (Set.Ici 0) 0 :=
      h_dir d
    have hnonneg :
        0 ≤
          (ContinuousLinearMap.toSpanSingleton ℝ (oneSidedDirectionalDeriv f x d)) (1 : ℝ) := by
      -- Apply the local-minimum derivative test to the ray restricted to `Ici 0`.
      exact h_ray_min.hasFDerivWithinAt_nonneg h_ray_deriv.hasFDerivWithinAt hone
    -- Evaluating the one-dimensional derivative functional at `1` recovers the directional
    -- derivative.
    simpa using hnonneg

/-- A Dini stationary point of a function that is locally Lipschitz there is Clarke stationary. -/
theorem IsDiniStationaryPoint.isClarkeStationaryPoint
    {f : X → ℝ} {x : X} (h : IsDiniStationaryPoint f x)
    (h_local : LocallyLipschitzAt f x) :
    IsClarkeStationaryPoint f x := by
  intro d
  -- The Dini derivative is nonnegative, and the Clarke derivative dominates it under local
  -- Lipschitz control.
  exact (h d).trans (lowerDiniDirectionalDeriv_le_clarke_of_locallyLipschitzAt h_local)

/-- A local minimizer is Clarke stationary if the function is locally Lipschitz there. -/
theorem IsLocalMin.isClarkeStationaryPoint
    {f : X → ℝ} {x : X}
    (h_min : IsLocalMin f x)
    (h_local : LocallyLipschitzAt f x) :
    IsClarkeStationaryPoint f x :=
  (h_min.isDiniStationaryPoint).isClarkeStationaryPoint h_local

/-- A local maximizer is Clarke stationary if the function is locally Lipschitz there. -/
theorem IsLocalMax.isClarkeStationaryPoint
    {f : X → ℝ} {x : X}
    (h_max : IsLocalMax f x)
    (h_local : LocallyLipschitzAt f x) :
    IsClarkeStationaryPoint f x := by
  have h_neg : IsClarkeStationaryPoint (-f) x :=
    h_max.neg.isClarkeStationaryPoint h_local.neg
  intro d
  have hnegd : 0 ≤ (-f)ᵒ(x; -d) := h_neg (-d)
  rw [← clarkeDirectionalDerivative_neg_direction f x h_local (-d), neg_neg] at hnegd
  exact hnegd

/-- A local extremum is Clarke stationary if the function is locally Lipschitz there. -/
theorem IsLocalExtr.isClarkeStationaryPoint
    {f : X → ℝ} {x : X}
    (h_ext : IsLocalExtr f x)
    (h_local : LocallyLipschitzAt f x) :
    IsClarkeStationaryPoint f x :=
  h_ext.elim
    (fun h_min ↦ h_min.isClarkeStationaryPoint h_local)
    (fun h_max ↦ h_max.isClarkeStationaryPoint h_local)

/-- If `f` is locally Lipschitz at a local extremum `xStar`, the zero continuous linear functional
belongs to the Clarke differential of `f` at `xStar`. -/
theorem zero_mem_clarkeDifferential_of_isLocalExtr
    (f : X → ℝ)
    (xStar : X)
    (h_local : LocallyLipschitzAt f xStar)
    (h_ext : IsLocalExtr f xStar) :
    (0 : StrongDual ℝ X) ∈ (∂ᶜ f) xStar :=
  isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential.mp
    (h_ext.isClarkeStationaryPoint h_local)

/-- A global minimizer of `f` is Clarke stationary if `f` is locally Lipschitz there. -/
theorem isClarkeStationaryPoint_of_isMinOn_univ
    (f : X → ℝ) {xStar : X}
    (h_min : IsMinOn f Set.univ xStar)
    (h_local : LocallyLipschitzAt f xStar) :
    IsClarkeStationaryPoint f xStar := by
  have h_localMin : IsLocalMin f xStar := h_min.isLocalMin (by simp)
  exact h_localMin.isClarkeStationaryPoint h_local

/-- If `f` is locally Lipschitz at a global minimizer `xStar`, the zero continuous linear
functional belongs to the Clarke differential of `f` at `xStar`. -/
theorem zero_mem_clarkeDifferential_of_isMinOn_univ
    (f : X → ℝ) {xStar : X}
    (h_min : IsMinOn f Set.univ xStar)
    (h_local : LocallyLipschitzAt f xStar) :
    (0 : StrongDual ℝ X) ∈ (∂ᶜ f) xStar :=
  isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential.mp
    (isClarkeStationaryPoint_of_isMinOn_univ f h_min h_local)

/-- If `f` is convex on the whole space and locally Lipschitz at `xStar`, then
`xStar` is a local minimizer whenever the zero continuous linear functional belongs
to the Clarke differential of `f` at `xStar`. -/
theorem ConvexOn.isLocalMin_of_zero_mem_clarkeDifferential
    (f : X → ℝ)
    (xStar : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_local : LocallyLipschitzAt f xStar)
    (h_zero : (0 : StrongDual ℝ X) ∈ (∂ᶜ f) xStar) :
    IsLocalMin f xStar := by
  have h_min : IsMinOn f Set.univ xStar := by
    simpa [isMinOn_univ_iff] using
      (mem_subdifferentialAt_iff f xStar 0).1 <| by
        rwa [← clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
          f xStar h_convex h_local]
  exact h_min.isLocalMin (by simp)

/-- For the real function `x ↦ min x 0`, the origin is Clarke stationary but fails
lower Dini stationarity, so the two conditions are distinct in general. -/
theorem exists_clarkeStationaryPoint_not_diniStationaryPoint :
    ∃ (f : ℝ → ℝ) (x : ℝ), IsClarkeStationaryPoint f x ∧ ¬ IsDiniStationaryPoint f x := by
  refine ⟨fun x : ℝ ↦ min x 0, 0, ?_, ?_⟩
  · have hmax : IsLocalMax (fun x : ℝ ↦ min x 0) 0 := by
      -- The function `min x 0` never exceeds its value at `0`, so `0` is a local maximum.
      change ∀ᶠ y in nhds (0 : ℝ), min y 0 ≤ min (0 : ℝ) 0
      exact Eventually.of_forall (fun y : ℝ ↦ by simp)
    have hlocal : LocallyLipschitzAt (fun x : ℝ ↦ min x 0) 0 := by
      -- A global Lipschitz bound for `min x 0` gives the required local Lipschitz witness.
      refine locallyLipschitzAt_of_closedBall (K := 1) ?_
      refine ⟨1, by norm_num, ?_⟩
      exact (LipschitzWith.min_const LipschitzWith.id 0).lipschitzOnWith
    exact hmax.isClarkeStationaryPoint hlocal
  · intro h_dini
    have hnonneg : (0 : EReal) ≤ ((-1 : ℝ) : EReal) := by
      simpa [lowerDiniDirectionalDeriv_min_zero_at_zero_neg_one] using h_dini (-1 : ℝ)
    have hlt : (((-1 : ℝ) : EReal) < 0) := by
      exact_mod_cast (show (-1 : ℝ) < 0 by norm_num)
    exact (not_le_of_gt hlt) hnonneg
