/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# From line derivatives to Fréchet derivatives

If a field of continuous linear maps represents every line derivative in a
neighborhood and is continuous in operator norm at the base point, its
value there is the Fréchet derivative. The proof bounds the linearization
error along short segments.

Within a set, line derivatives are characterized by limits of directional
difference quotients along admissible nonzero times. The totalized quotient
has value zero at time zero, so including zero forces any limit to be zero
when the base point belongs to the set.
-/

public section

universe u v

open scoped Topology

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A neighborhood of `x` contains every sufficiently short segment
`x + t • h` with `t ∈ [0, 1]`. -/
private lemma short_segment_subset_field_domain
    {U : Set H} {x : H} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, ∀ ⦃h : H⦄ ⦃t : ℝ⦄, ‖h‖ < r → t ∈ Set.Icc (0 : ℝ) 1 → x + t • h ∈ U := by
  rcases Metric.mem_nhds_iff.1 hU with ⟨r, hrpos, hr⟩
  refine ⟨r, hrpos, ?_⟩
  intro h t hh ht
  apply hr
  have ht_nonneg : 0 ≤ t := ht.1
  have ht_le_one : t ≤ 1 := ht.2
  have hnorm : ‖t • h‖ < r := by
    calc
      ‖t • h‖ = ‖t‖ * ‖h‖ := norm_smul t h
      _ = t * ‖h‖ := by rw [Real.norm_of_nonneg ht_nonneg]
      _ ≤ 1 * ‖h‖ := by gcongr
      _ = ‖h‖ := by ring
      _ < r := hh
  simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hnorm

/-- Line derivatives determine the derivative of the segment curve
`s ↦ T (x + s • h)` at an arbitrary parameter `t`. -/
private lemma segment_curve_hasDerivAt
    {T : H → K} {DT : H → H →L[ℝ] K} {U : Set H} {x h : H} {t : ℝ}
    (hGateaux : ∀ y ∈ U, ∀ v : H, HasLineDerivAt ℝ T (DT y v) y v)
    (ht : x + t • h ∈ U) :
    HasDerivAt (fun s : ℝ ↦ T (x + s • h)) (DT (x + t • h) h) t := by
  -- Recenter the line-derivative statement at `x + t • h` and convert the time shift back to `t`.
  let path : ℝ → K := fun s ↦ T ((x + t • h) + s • h)
  have hLine : HasDerivAt path (DT (x + t • h) h) 0 := by
    simpa [HasLineDerivAt, path] using hGateaux (x + t • h) ht h
  have hLineShift : HasDerivAt path (DT (x + t • h) h) (-t + t) := by
    simpa using hLine
  simpa [path, add_assoc, add_left_comm, add_comm, add_smul, smul_add, mul_comm, mul_left_comm,
    mul_assoc, one_smul] using HasDerivAt.comp_const_add (-t) t hLineShift

/-- The segment remainder has derivative
`((DT (x + t • h) - DT x) h)` within `[0, 1]`. -/
private lemma segment_remainder_hasDerivWithinAt
    {T : H → K} {DT : H → H →L[ℝ] K} {U : Set H} {x h : H} {t : ℝ}
    (hGateaux : ∀ y ∈ U, ∀ v : H, HasLineDerivAt ℝ T (DT y v) y v)
    (_ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hxt : x + t • h ∈ U) :
    HasDerivWithinAt
      (fun s : ℝ ↦ T (x + s • h) - T x - s • DT x h)
      ((DT (x + t • h) - DT x) h) (Set.Icc (0 : ℝ) 1) t := by
  -- Differentiate the three terms separately, then simplify the resulting linear expression.
  have hcurve :
      HasDerivAt (fun s : ℝ ↦ T (x + s • h)) (DT (x + t • h) h) t :=
    segment_curve_hasDerivAt hGateaux hxt
  have hlinear : HasDerivAt (fun s : ℝ ↦ s • DT x h) (DT x h) t := by
    simpa using (hasDerivAt_id' t).smul_const (DT x h)
  have hrem : HasDerivWithinAt
      (fun s : ℝ ↦ T (x + s • h) - T x - s • DT x h)
      (DT (x + t • h) h - DT x h) (Set.Icc (0 : ℝ) 1) t :=
    ((hcurve.sub_const (T x)).sub hlinear).hasDerivWithinAt.congr
      (fun _ _ ↦ rfl) rfl
  simpa only [sub_apply] using hrem

/-- Continuity of the operator field at `x` gives a uniform bound on the
remainder derivative along every short segment issuing from `x`. -/
private lemma uniform_operator_bound_on_short_segments
    {DT : H → H →L[ℝ] K} {U : Set H} {x : H}
    (hU : U ∈ 𝓝 x) (hcont : ContinuousWithinAt DT U x) :
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃h : H⦄ ⦃t : ℝ⦄,
      ‖h‖ < δ → t ∈ Set.Icc (0 : ℝ) 1 →
      ‖((DT (x + t • h) - DT x) h)‖ ≤ ε * ‖h‖ := by
  intro ε εpos
  rcases short_segment_subset_field_domain hU with ⟨r, hrpos, hr⟩
  have hcontAt : ContinuousAt DT x := hcont.continuousAt hU
  rcases Metric.continuousAt_iff.1 hcontAt ε εpos with ⟨η, hηpos, hη⟩
  refine ⟨min r η, lt_min hrpos hηpos, ?_⟩
  intro h t hh ht
  have hdist : dist (x + t • h) x < η := by
    have hdist_le : dist (x + t • h) x ≤ ‖h‖ := by
      have ht_nonneg : 0 ≤ t := ht.1
      have ht_le_one : t ≤ 1 := ht.2
      calc
        dist (x + t • h) x = ‖t • h‖ := by
          simp [dist_eq_norm, sub_eq_add_neg, add_assoc]
        _ = ‖t‖ * ‖h‖ := norm_smul t h
        _ = t * ‖h‖ := by rw [Real.norm_of_nonneg ht_nonneg]
        _ ≤ 1 * ‖h‖ := by gcongr
        _ = ‖h‖ := by ring
    exact lt_of_le_of_lt hdist_le (lt_of_lt_of_le hh (min_le_right _ _))
  have hnorm_op : ‖DT (x + t • h) - DT x‖ < ε := by
    simpa [dist_eq_norm] using hη hdist
  calc
    ‖((DT (x + t • h) - DT x) h)‖ ≤ ‖DT (x + t • h) - DT x‖ * ‖h‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε * ‖h‖ := by gcongr

/-- If a continuous linear operator field `DT` represents every line derivative of `T` on a
neighborhood `U` of `x`, and `DT` is continuous at `x` along `U` for the operator norm, then `T`
has Fréchet derivative `DT x` at `x`. -/
-- Proof sketch: restrict `T` to short line segments `t ↦ x + t • v`, identify the derivative of
-- this curve with `DT (x + t • v) v`, and integrate along `[0, 1]`; continuity of `DT` at `x`
-- then makes the remainder term `o (‖v‖)`.
theorem hasFDerivAt_of_hasLineDerivAt_of_continuousWithinAt
    {T : H → K} {DT : H → H →L[ℝ] K} {U : Set H} {x : H}
    (hU : U ∈ 𝓝 x)
    (hLine : ∀ y ∈ U, ∀ v, HasLineDerivAt ℝ T (DT y v) y v)
    (hcont : ContinuousWithinAt DT U x) :
    HasFDerivAt T (DT x) x := by
  -- We prove the small-o remainder estimate by controlling `T` along short line segments.
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε εpos
  rcases short_segment_subset_field_domain hU with ⟨r, hrpos, hr⟩
  rcases uniform_operator_bound_on_short_segments hU hcont ε εpos with ⟨δ, hδpos, hδ⟩
  refine Metric.eventually_nhds_iff.2 ⟨min r δ, lt_min hrpos hδpos, ?_⟩
  intro h hh
  have hhnorm : ‖h‖ < min r δ := by
    simpa [dist_eq_norm] using hh
  have hh_r : ‖h‖ < r := lt_of_lt_of_le hhnorm (min_le_left _ _)
  have hh_δ : ‖h‖ < δ := lt_of_lt_of_le hhnorm (min_le_right _ _)
  have hseg :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → x + t • h ∈ U := by
    intro t ht
    exact hr hh_r ht
  have hderiv :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt
          (fun s : ℝ ↦ T (x + s • h) - T x - s • DT x h)
          ((DT (x + t • h) - DT x) h) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    exact segment_remainder_hasDerivWithinAt hLine ht (hseg ht)
  have hbound :
      ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖((DT (x + t • h) - DT x) h)‖ ≤ ε * ‖h‖ := by
    intro t ht
    exact hδ hh_δ (Set.Ico_subset_Icc_self ht)
  -- The one-dimensional mean-value estimate turns the derivative bound
  -- into the desired remainder bound.
  have hmv :
      ‖(T (x + (1 : ℝ) • h) - T x - (1 : ℝ) • DT x h) -
          (T (x + (0 : ℝ) • h) - T x - (0 : ℝ) • DT x h)‖ ≤ ε * ‖h‖ := by
    simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  simpa using hmv


/-- The line derivative within `s` equals `L` exactly when the directional difference quotient
tends to `L` along nonzero times whose line points belong to `s`. -/
theorem hasLineDerivWithinAt_iff_tendsto_directionalQuotient
    {s : Set H} {f : H → K} {x v : H} {L : K} :
    HasLineDerivWithinAt ℝ f L s x v ↔
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
        (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x + t • v ∈ s}) (𝓝 L) := by
  have hset : ((fun t : ℝ ↦ x + t • v) ⁻¹' s) \ ({0} : Set ℝ) =
      {t : ℝ | t ≠ 0 ∧ x + t • v ∈ s} := by
    ext t
    simp [and_comm]
  have hquotient : slope (fun t : ℝ ↦ f (x + t • v)) 0 =
      (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) := by
    funext t
    simp [slope_def_module]
  rw [HasLineDerivWithinAt, hasDerivWithinAt_iff_tendsto_slope, hset, hquotient]

/-- At an interior point `x` of `s`, a Fréchet derivative `f'` within `s` gives the limit
`f' v` of the directional difference quotient along nonzero times with `x + t • v ∈ s`. -/
theorem HasFDerivWithinAt.tendsto_directionalQuotientWithin_punctured
    {s : Set H} {f : H → K} {x v : H} {f' : H →L[ℝ] K}
    (hf : HasFDerivWithinAt f f' s x) (hx : x ∈ interior s) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x + t • v ∈ s}) (𝓝 (f' v)) := by
  have hline := (hf.hasFDerivAt (mem_interior_iff_mem_nhds.mp hx)).hasLineDerivAt v
  exact hline.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ ht ↦ ht.1)

/-- If the base point `x` belongs to `s`, the directional difference quotient converges to
`L` along admissible times including zero exactly when `L = 0` and the quotient converges to
`L` along the nonzero admissible times. -/
theorem tendsto_directionalQuotientWithin_iff_eq_zero_and_punctured
    {s : Set H} {f : H → K} {x v : H} {L : K} (hx : x ∈ s) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
      (nhdsWithin (0 : ℝ) {t : ℝ | x + t • v ∈ s}) (𝓝 L) ↔
    L = 0 ∧
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
        (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x + t • v ∈ s}) (𝓝 L) := by
  let q : ℝ → K := fun t ↦ t⁻¹ • (f (x + t • v) - f x)
  change Filter.Tendsto q _ _ ↔ L = 0 ∧ Filter.Tendsto q _ _
  have hq : q 0 = 0 := by simp [q]
  have hzero : (0 : ℝ) ∈ {t : ℝ | x + t • v ∈ s} := by simpa using hx
  have hpure : Filter.Tendsto q (pure 0) (𝓝 0) :=
    hq ▸ tendsto_pure_nhds q 0
  constructor
  · intro h
    exact ⟨tendsto_nhds_unique (h.mono_left (pure_le_nhdsWithin hzero)) hpure,
      h.mono_left (nhdsWithin_mono _ fun _ ht ↦ ht.2)⟩
  · rintro ⟨rfl, hpunctured⟩
    have hinsert :
        {t : ℝ | x + t • v ∈ s} = insert 0 {t : ℝ | t ≠ 0 ∧ x + t • v ∈ s} := by
      ext t
      by_cases ht : t = 0
      · subst t
        simpa using hzero
      · simp [ht]
    rw [hinsert, nhdsWithin_insert]
    exact hpure.sup hpunctured

/-- At an interior point `x` of `s` with Fréchet derivative `f'` within `s`, the
directional quotient converges to `f' v` along admissible times including zero exactly when
`f' v = 0`. -/
theorem HasFDerivWithinAt.tendsto_directionalQuotientWithin_iff_eq_zero
    {s : Set H} {f : H → K} {x v : H} {f' : H →L[ℝ] K}
    (hf : HasFDerivWithinAt f f' s x) (hx : x ∈ interior s) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
      (nhdsWithin (0 : ℝ) {t : ℝ | x + t • v ∈ s}) (𝓝 (f' v)) ↔ f' v = 0 := by
  rw [tendsto_directionalQuotientWithin_iff_eq_zero_and_punctured (interior_subset hx)]
  exact and_iff_left (hf.tendsto_directionalQuotientWithin_punctured hx)
