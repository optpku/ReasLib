/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Calculus.LineDeriv.FDeriv

/-!
# Gâteaux derivatives in real normed spaces

The within-set Gâteaux derivative is a continuous linear map giving the
right-hand derivative along each direction, with a short radial segment in the
set in every direction. The module relates this definition to directional
difference quotients and two-sided line derivatives. It also defines the second
Gâteaux derivative by differentiating a specified first-derivative field.

A Fréchet derivative within a neighborhood yields a Gâteaux derivative there.
Conversely, a Gâteaux derivative field on a neighborhood gives a Fréchet derivative
at a point of operator-norm continuity. The chain rule covers a Gâteaux
differentiable inner map and a Fréchet differentiable outer map.
-/

@[expose] public section

universe u v w

open scoped Topology

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A set `C` admits short positive line segments from `x` in every direction. -/
def HasRadialSegmentsAt (C : Set H) (x : H) : Prop :=
  ∀ y : H, ∃ α : ℝ, 0 < α ∧ ∀ t ∈ Set.Icc (0 : ℝ) α, x + t • y ∈ C

/-- `A` is the Gâteaux derivative of `T` at `x` within `C` if every direction
from `x` stays in `C` along some short positive segment and the restriction of `T` to each affine
line through `x` has the one-sided derivative `A y` at `0`. -/
def HasGateauxDerivativeWithinAt (T : H → K) (A : H →L[ℝ] K) (C : Set H) (x : H) : Prop :=
  HasRadialSegmentsAt C x ∧
    ∀ y : H,
      HasDerivWithinAt (fun α : ℝ ↦ T (x + α • y)) (A y) (Set.Ioi 0) 0

/-- `T` has Gâteaux derivative `A` at `x` if it has this derivative within the whole space. -/
abbrev HasGateauxDerivativeAt (T : H → K) (A : H →L[ℝ] K) (x : H) : Prop :=
  HasGateauxDerivativeWithinAt T A Set.univ x

/-- `T` is Gâteaux differentiable within `C` at `x` if it admits some Gâteaux derivative there. -/
abbrev GateauxDifferentiableWithinAt (T : H → K) (C : Set H) (x : H) : Prop :=
  ∃ A : H →L[ℝ] K, HasGateauxDerivativeWithinAt T A C x

/-- `T` is Gâteaux differentiable at `x` if it is Gâteaux differentiable within the whole space. -/
abbrev GateauxDifferentiableAt (T : H → K) (x : H) : Prop :=
  ∃ A : H →L[ℝ] K, HasGateauxDerivativeAt T A x

/-- `T` is Gâteaux differentiable on `C` if it is Gâteaux differentiable at every point of `C`. -/
def GateauxDifferentiableOn (T : H → K) (C : Set H) : Prop :=
  ∀ x ∈ C, GateauxDifferentiableWithinAt T C x

/-- A derivative field `DT` on `C` assigns to each point of `C` a Gâteaux derivative of `T`. -/
def HasGateauxDerivativeOn (T : H → K) (DT : H → H →L[ℝ] K) (C : Set H) : Prop :=
  ∀ x ∈ C, HasGateauxDerivativeWithinAt T (DT x) C x

/-- Relative to a first-derivative field `DT`, `A₂` is a second Gâteaux
derivative of `T` at `x` within `C` if `DT x` is a Gâteaux derivative of `T` at `x` within `C`
and the operator field `DT` has Gâteaux derivative `A₂` there. -/
def HasGateauxSecondDerivativeWithinAt
    (T : H → K) (DT : H → H →L[ℝ] K) (C : Set H)
    (x : H) (A₂ : H →L[ℝ] (H →L[ℝ] K)) : Prop :=
  HasGateauxDerivativeWithinAt T (DT x) C x ∧ HasGateauxDerivativeWithinAt DT A₂ C x

/-- A neighborhood of `x` contains a short positive line segment from `x` in every direction. -/
theorem HasRadialSegmentsAt.of_mem_nhds
    {C : Set H} {x : H} (hC : C ∈ 𝓝 x) :
    HasRadialSegmentsAt C x := by
  intro y
  rcases Metric.mem_nhds_iff.1 hC with ⟨r, hrpos, hrC⟩
  refine ⟨r / (‖y‖ + 1), by positivity, ?_⟩
  intro t ht
  apply hrC
  have ht_nonneg : 0 ≤ t := ht.1
  have hy_pos : 0 < ‖y‖ + 1 := by positivity
  calc
    dist (x + t • y) x = ‖t • y‖ := by
      simp [dist_eq_norm, sub_eq_add_neg, add_assoc]
    _ = ‖t‖ * ‖y‖ := norm_smul t y
    _ = t * ‖y‖ := by rw [Real.norm_of_nonneg ht_nonneg]
    _ ≤ (r / (‖y‖ + 1)) * ‖y‖ := by nlinarith [ht.2, norm_nonneg y]
    _ < (r / (‖y‖ + 1)) * (‖y‖ + 1) := by
      gcongr
      linarith [norm_nonneg y]
    _ = r := by field_simp [hy_pos.ne']

/-- The whole space admits radial segments at every point. -/
theorem HasRadialSegmentsAt.univ (x : H) : HasRadialSegmentsAt (Set.univ : Set H) x :=
  HasRadialSegmentsAt.of_mem_nhds Filter.univ_mem

/-- A Fréchet derivative within a neighborhood gives the corresponding Gâteaux derivative. -/
theorem HasFDerivWithinAt.hasGateauxDerivativeWithinAt
    {C : Set H} {T : H → K} {x : H} {A : H →L[ℝ] K}
    (hT : HasFDerivWithinAt T A C x) (hC : C ∈ 𝓝 x) :
    HasGateauxDerivativeWithinAt T A C x := by
  refine ⟨HasRadialSegmentsAt.of_mem_nhds hC, ?_⟩
  intro y
  simpa [HasLineDerivAt] using
    (((hT.hasLineDerivWithinAt y).hasLineDerivAt hC).hasDerivWithinAt :
      HasDerivWithinAt (fun α : ℝ ↦ T (x + α • y)) (A y) (Set.Ioi 0) 0)

/-- A Fréchet derivative gives the corresponding Gâteaux derivative in the whole space. -/
theorem HasFDerivAt.hasGateauxDerivativeAt
    {T : H → K} {x : H} {A : H →L[ℝ] K}
    (hT : HasFDerivAt T A x) :
    HasGateauxDerivativeAt T A x := by
  simpa [HasGateauxDerivativeAt] using
    hT.hasFDerivWithinAt.hasGateauxDerivativeWithinAt Filter.univ_mem

/-- If `R` has Fréchet derivative `B` at `T x` and `T` has Gâteaux derivative `A` within `U`
at `x`, then `R ∘ T` has Gâteaux derivative `B.comp A` within `U` at `x`. -/
theorem HasFDerivAt.comp_hasGateauxDerivativeWithinAt
    {H : Type u} {G : Type v} {K : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : Set H} {x : H} {T : H → G} {R : G → K}
    {A : H →L[ℝ] G} {B : G →L[ℝ] K}
    (hR : HasFDerivAt R B (T x))
    (hTg : HasGateauxDerivativeWithinAt T A U x) :
    HasGateauxDerivativeWithinAt (R ∘ T) (B.comp A) U x := by
  rcases hTg with ⟨hSegments, hdir⟩
  refine ⟨hSegments, ?_⟩
  intro y
  let path : ℝ → G := fun α ↦ T (x + α • y)
  have hpath : HasDerivWithinAt path (A y) (Set.Ioi 0) 0 := hdir y
  have hRpath : HasFDerivAt R B (path 0) := by
    simpa [path] using hR
  change HasDerivWithinAt (R ∘ path) (B (A y)) (Set.Ioi 0) 0
  exact hRpath.comp_hasDerivWithinAt 0 hpath

/-- If `R` has Fréchet derivative `B` at `T x` and `T` has Gâteaux derivative `A` within `U`
at `x`, then `R ∘ T` has Gâteaux derivative `B.comp A` within `U` at `x`. If `T` also has
Fréchet derivative `A` at `x`, then `R ∘ T` has Fréchet derivative `B.comp A` at `x`. -/
theorem HasFDerivAt.comp_gateaux_and_fderiv
    {H : Type u} {G : Type v} {K : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : Set H} {x : H} {T : H → G} {R : G → K}
    {A : H →L[ℝ] G} {B : G →L[ℝ] K}
    (hR : HasFDerivAt R B (T x))
    (hTg : HasGateauxDerivativeWithinAt T A U x) :
    HasGateauxDerivativeWithinAt (R ∘ T) (B.comp A) U x ∧
      (HasFDerivAt T A x → HasFDerivAt (R ∘ T) (B.comp A) x) := by
  refine ⟨hR.comp_hasGateauxDerivativeWithinAt hTg, ?_⟩
  intro hT
  simpa [Function.comp] using hR.comp x hT

/-- A Gâteaux derivative within `C` yields the corresponding two-sided line derivative. -/
theorem HasGateauxDerivativeWithinAt.hasLineDerivAt
    {C : Set H} {T : H → K} {x : H} {A : H →L[ℝ] K}
    (hT : HasGateauxDerivativeWithinAt T A C x) (y : H) :
    HasLineDerivAt ℝ T (A y) x y := by
  let path : ℝ → K := fun t ↦ T (x + t • y)
  have hright : HasDerivWithinAt path (A y) (Set.Ioi 0) 0 := by
    simpa [path] using hT.2 y
  have hleftAux : HasDerivWithinAt path (A y) (Set.Iio 0) 0 := by
    let negPath : ℝ → K := fun s ↦ T (x + s • (-y))
    have hneg : HasDerivWithinAt negPath (A (-y)) (Set.Ioi 0) 0 := by
      simpa [negPath] using hT.2 (-y)
    have hnegTendsto :
        Filter.Tendsto (slope negPath 0) (𝓝[Set.Ioi 0] 0) (𝓝 (A (-y))) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hneg
    have hnegMap :
        Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[Set.Iio 0] 0) (𝓝[Set.Ioi 0] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [ContinuousWithinAt] using
          (continuous_neg.continuousAt.continuousWithinAt :
            ContinuousWithinAt (fun t : ℝ ↦ -t) (Set.Iio 0) 0)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [Set.mem_Iio, Set.mem_Ioi] using neg_pos.mpr (show t < 0 by simpa using ht)
    have hcomp :
        Filter.Tendsto (fun t : ℝ ↦ slope negPath 0 (-t)) (𝓝[Set.Iio 0] 0) (𝓝 (A (-y))) :=
      hnegTendsto.comp hnegMap
    have hleftTendsto :
        Filter.Tendsto (fun t : ℝ ↦ slope path 0 t) (𝓝[Set.Iio 0] 0) (𝓝 (A y)) := by
      convert hcomp.neg using 1
      · ext t
        by_cases ht : t = 0
        · simp [ht, path, negPath]
        · rw [slope_def_module, slope_def_module]
          simp [path, negPath]
      · simp
    exact (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Set.Iio 0 by simp)).2 hleftTendsto
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · exact (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Set.Iio 0 by simp)).1 hleftAux
  · exact (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Set.Ioi 0 by simp)).1 hright

/-- If `DT` gives the Gâteaux derivative of `T` within a neighborhood `U` at each point of `U`
and is continuous within `U` at `x` in the operator norm, then `T` has Fréchet derivative `DT x`
at `x`. -/
theorem HasGateauxDerivativeOn.hasFDerivAt
    {T : H → K} {DT : H → H →L[ℝ] K} {U : Set H} {x : H}
    (hU : U ∈ 𝓝 x)
    (hGateaux : HasGateauxDerivativeOn T DT U)
    (hcont : ContinuousWithinAt DT U x) :
    HasFDerivAt T (DT x) x :=
  hasFDerivAt_of_hasLineDerivAt_of_continuousWithinAt hU
    (fun y hy v ↦ (hGateaux y hy).hasLineDerivAt v) hcont

/-- In the whole space, a Gâteaux derivative yields the corresponding line derivative in every
direction. -/
theorem HasGateauxDerivativeAt.hasLineDerivAt
    {T : H → K} {x : H} {A : H →L[ℝ] K}
    (hT : HasGateauxDerivativeAt T A x) (y : H) :
    HasLineDerivAt ℝ T (A y) x y :=
  HasGateauxDerivativeWithinAt.hasLineDerivAt hT y

/-- Whole-space Gâteaux differentiability is exactly the existence of the corresponding line
derivative in every direction. -/
theorem HasGateauxDerivativeAt.iff_forall_hasLineDerivAt
    {T : H → K} {x : H} {A : H →L[ℝ] K} :
    HasGateauxDerivativeAt T A x ↔ ∀ y : H, HasLineDerivAt ℝ T (A y) x y := by
  constructor
  · intro hT y
    exact HasGateauxDerivativeAt.hasLineDerivAt hT y
  · intro hT
    refine ⟨HasRadialSegmentsAt.univ x, ?_⟩
    intro y
    simpa [HasLineDerivAt] using (hT y).hasDerivWithinAt

/-- The one-sided line-derivative formulation is equivalent to
the convergence of directional difference quotients to `A y` as the scalar tends to `0` from the
right. -/
theorem HasGateauxDerivativeWithinAt.iff_tendsto_quotient
    {C : Set H} {T : H → K} {x : H} {A : H →L[ℝ] K} :
    HasGateauxDerivativeWithinAt T A C x ↔
      HasRadialSegmentsAt C x ∧
        ∀ y : H,
          Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) := by
  constructor
  · rintro ⟨hSegments, hDeriv⟩
    refine ⟨hSegments, ?_⟩
    intro y
    let path : ℝ → K := fun α ↦ T (x + α • y)
    have hpath : HasDerivWithinAt path (A y) (Set.Ioi 0) 0 := hDeriv y
    have htendsto :
        Filter.Tendsto (slope path 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hpath
    have hslope :
        slope path 0 = fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x) := by
      ext α
      simp [path, slope_def_module, one_div]
    simpa [hslope] using htendsto
  · rintro ⟨hSegments, hTendsto⟩
    refine ⟨hSegments, ?_⟩
    intro y
    let path : ℝ → K := fun α ↦ T (x + α • y)
    have hslope :
        slope path 0 = fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x) := by
      ext α
      simp [path, slope_def_module, one_div]
    have htendsto :
        Filter.Tendsto (slope path 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) := by
      rw [hslope]
      exact hTendsto y
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).2 htendsto

/-- A Gâteaux derivative provides the directional difference quotient limit. -/
theorem HasGateauxDerivativeWithinAt.tendsto_directionalDifferenceQuotient
    {C : Set H} {T : H → K} {x : H} {A : H →L[ℝ] K}
    (h : HasGateauxDerivativeWithinAt T A C x) :
    ∀ y : H,
      Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) :=
  (HasGateauxDerivativeWithinAt.iff_tendsto_quotient.1 h).2

/-- If `T` has Fréchet derivative `A` at `x` within a neighborhood `C` of `x`, then its
directional difference quotient in every direction `y` tends to `A y` as the step tends to zero
from the right. The same operator `A` is the Gâteaux derivative at `x` within `C`. -/
theorem HasFDerivWithinAt.tendsto_directionalDifferenceQuotient
    {C : Set H} {T : H → K} {x : H} {A : H →L[ℝ] K}
    (hT : HasFDerivWithinAt T A C x) (hC : C ∈ 𝓝 x) :
    ∀ y : H,
      Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) := by
  simpa using
    (hT.hasGateauxDerivativeWithinAt hC).tendsto_directionalDifferenceQuotient

/-- A second Gâteaux derivative within `C` requires that `DT x` differentiate `T` at `x`
within `C` and that `C` admit radial segments at `x` and the
operator directional difference quotients of `DT` converge to `A₂ y` from the right in every direction `y`. -/
theorem HasGateauxSecondDerivativeWithinAt.iff_tendsto_quotient
    {C : Set H} {T : H → K} {DT : H → H →L[ℝ] K} {x : H}
    {A₂ : H →L[ℝ] (H →L[ℝ] K)} :
    HasGateauxSecondDerivativeWithinAt T DT C x A₂ ↔
      HasGateauxDerivativeWithinAt T (DT x) C x ∧
        HasRadialSegmentsAt C x ∧
          ∀ y : H,
            Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (DT (x + α • y) - DT x))
              (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A₂ y)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, HasGateauxDerivativeWithinAt.iff_tendsto_quotient.1 h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, HasGateauxDerivativeWithinAt.iff_tendsto_quotient.2 h₂⟩

/-- A second Gâteaux derivative at `x` provides the corresponding first Gâteaux derivative there. -/
theorem HasGateauxSecondDerivativeWithinAt.hasFirstDerivative
    {C : Set H} {T : H → K} {DT : H → H →L[ℝ] K} {x : H}
    {A₂ : H →L[ℝ] (H →L[ℝ] K)}
    (h : HasGateauxSecondDerivativeWithinAt T DT C x A₂) :
    HasGateauxDerivativeWithinAt T (DT x) C x :=
  h.1

/-- A second Gâteaux derivative at `x` differentiates the derivative field `DT` at `x`. -/
theorem HasGateauxSecondDerivativeWithinAt.hasFieldDerivative
    {C : Set H} {T : H → K} {DT : H → H →L[ℝ] K} {x : H}
    {A₂ : H →L[ℝ] (H →L[ℝ] K)}
    (h : HasGateauxSecondDerivativeWithinAt T DT C x A₂) :
    HasGateauxDerivativeWithinAt DT A₂ C x :=
  h.2

/-- A second Gâteaux derivative gives the operator directional difference quotient limit
for the derivative field `DT`. -/
theorem HasGateauxSecondDerivativeWithinAt.tendsto_quotient
    {C : Set H} {T : H → K} {DT : H → H →L[ℝ] K} {x : H}
    {A₂ : H →L[ℝ] (H →L[ℝ] K)}
    (h : HasGateauxSecondDerivativeWithinAt T DT C x A₂) :
    ∀ y : H,
      Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (DT (x + α • y) - DT x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A₂ y)) :=
  (HasGateauxSecondDerivativeWithinAt.iff_tendsto_quotient.1 h).2.2

/-- In the whole space, a Gâteaux derivative is characterized by the right-hand
directional difference quotient limit in every direction. -/
theorem hasGateauxDerivativeAt_iff_tendsto_directionalDifferenceQuotient
    {T : H → K} {x : H} {A : H →L[ℝ] K} :
    HasGateauxDerivativeAt T A x ↔
      ∀ y : H,
        Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) := by
  have hiff :
      HasGateauxDerivativeWithinAt T A Set.univ x ↔
        HasRadialSegmentsAt (Set.univ : Set H) x ∧
          ∀ y : H,
            Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x))
              (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) :=
    HasGateauxDerivativeWithinAt.iff_tendsto_quotient
  simpa [HasGateauxDerivativeAt, HasRadialSegmentsAt.univ] using hiff

/-- A Gâteaux derivative in the whole space provides the directional difference quotient
limit. -/
theorem HasGateauxDerivativeAt.tendsto_directionalDifferenceQuotient
    {T : H → K} {x : H} {A : H →L[ℝ] K}
    (h : HasGateauxDerivativeAt T A x) :
    ∀ y : H,
      Filter.Tendsto (fun α : ℝ ↦ (1 / α) • (T (x + α • y) - T x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) :=
  hasGateauxDerivativeAt_iff_tendsto_directionalDifferenceQuotient.1 h

/-- A Gâteaux derivative at `x` forces the directional segment condition at `x`. -/
theorem HasGateauxDerivativeWithinAt.hasRadialSegmentsAt
    {C : Set H} {T : H → K} {x : H} {A : H →L[ℝ] K}
    (h : HasGateauxDerivativeWithinAt T A C x) :
    HasRadialSegmentsAt C x :=
  h.1

/-- `T` is Gâteaux differentiable within `C` at `x` exactly when it admits some Gâteaux derivative
there. -/
theorem GateauxDifferentiableWithinAt.iff_exists
    {C : Set H} {T : H → K} {x : H} :
    GateauxDifferentiableWithinAt T C x ↔
      ∃ A : H →L[ℝ] K, HasGateauxDerivativeWithinAt T A C x :=
  Iff.rfl

/-- `T` is Gâteaux differentiable at `x` exactly when it admits some Gâteaux derivative there. -/
theorem GateauxDifferentiableAt.iff_exists
    {T : H → K} {x : H} :
    GateauxDifferentiableAt T x ↔ ∃ A : H →L[ℝ] K, HasGateauxDerivativeAt T A x :=
  Iff.rfl
