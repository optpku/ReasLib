/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Subsequence
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Closed linear images of the nonnegative orthant

Every vector in a linear image of a finite-dimensional nonnegative orthant
has a nonnegative preimage of minimum norm. For a convergent sequence of
image vectors, the minimum-norm preimages form a bounded sequence. The
boundedness argument rules out escape to infinity by subtracting a
nonnegative kernel direction obtained from normalized preimages.

A convergent subsequence of the bounded preimages then gives a nonnegative
preimage of the limit, proving that the linear image is closed.
-/

@[expose] public section

namespace NonnegativeOrthant

variable {m n : ℕ}

/-- Every point in the linear image of a finite-dimensional nonnegative orthant
has a nonnegative preimage of minimum norm. -/
theorem exists_minNorm_preimage
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {z : Fin n → ℝ}
    (hz : z ∈ f '' Set.Ici (0 : Fin m → ℝ)) :
    ∃ y ∈ Set.Ici (0 : Fin m → ℝ), f y = z ∧
      ∀ y' ∈ Set.Ici (0 : Fin m → ℝ), f y' = z → ‖y‖ ≤ ‖y'‖ := by
  rcases hz with ⟨y₀, hy₀, rfl⟩
  let K : Set (Fin m → ℝ) :=
    Set.Ici (0 : Fin m → ℝ) ∩ (f ⁻¹' {f y₀} ∩ Metric.closedBall 0 ‖y₀‖)
  have hfcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hKclosed : IsClosed K := by
    -- The feasible set is an intersection of closed constraints and a compact closed ball.
    refine isClosed_Ici.inter ?_
    refine (isClosed_singleton.preimage hfcont).inter Metric.isClosed_closedBall
  have hKcompact : IsCompact K := by
    refine (isCompact_closedBall (0 : Fin m → ℝ) ‖y₀‖).of_isClosed_subset hKclosed ?_
    intro y hy
    exact hy.2.2
  have hKnonempty : K.Nonempty := by
    refine ⟨y₀, hy₀, ?_⟩
    refine ⟨by simp, ?_⟩
    simp [Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨y, hyK, hyMin⟩ :=
    hKcompact.exists_isMinOn hKnonempty continuous_norm.continuousOn
  refine ⟨y, hyK.1, hyK.2.1, ?_⟩
  intro y' hy' hy'_map
  have hy_le_y₀ : ‖y‖ ≤ ‖y₀‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hyK.2.2
  by_cases hy'ball : ‖y'‖ ≤ ‖y₀‖
  · -- Inside the compact feasible slice, minimality is built into `hyMin`.
    exact hyMin ⟨hy', by simp [hy'_map], by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy'ball⟩
  · -- Outside the controlling ball, the minimizer is automatically no larger.
    exact le_trans hy_le_y₀ (le_of_not_ge hy'ball)

/-- A linear map applied to a nonnegative vector is the conical sum of its standard
basis images over the strictly positive support. -/
theorem linearMap_apply_eq_sum_positiveSupport
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (y : Fin m → ℝ)
    (hy : y ∈ Set.Ici (0 : Fin m → ℝ)) :
    f y =
      (Finset.univ.filter (fun i ↦ 0 < y i)).sum
        (fun i ↦ y i • f (fun j ↦ if i = j then 1 else 0)) := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  rw [Finset.sum_filter_of_ne]
  intro i _ hi_term
  have hyi_ne : y i ≠ 0 := by
    intro hyi
    apply hi_term
    simp [hyi]
  exact lt_of_le_of_ne (hy i) (by simpa [eq_comm] using hyi_ne)

/-- A convergent sequence of nonnegative vectors eventually remains nonnegative
after subtracting half its nonnegative limit. -/
theorem eventually_sub_half_limit_mem_Ici
    {u : Fin m → ℝ} {v : ℕ → Fin m → ℝ}
    (hv : Filter.Tendsto v Filter.atTop (nhds u))
    (hu : u ∈ Set.Ici (0 : Fin m → ℝ))
    (hv_nonneg : ∀ k, v k ∈ Set.Ici (0 : Fin m → ℝ)) :
    ∀ᶠ k in Filter.atTop, v k - (1 / 2 : ℝ) • u ∈ Set.Ici (0 : Fin m → ℝ) := by
  rw [tendsto_pi_nhds] at hv
  have hcoord :
      ∀ i : Fin m, ∀ᶠ k in Filter.atTop, 0 ≤ v k i - (1 / 2 : ℝ) * u i := by
    intro i
    by_cases hui : u i = 0
    · -- When the limit coordinate vanishes, the original orthant constraint is enough.
      filter_upwards [Filter.Eventually.of_forall fun k => hv_nonneg k i] with k hk
      simpa [hui]
    · have hui_pos : 0 < u i := lt_of_le_of_ne (hu i) (by simpa [eq_comm] using hui)
      have hball :
          Metric.ball (u i) (u i / 2) ∈ nhds (u i) := Metric.ball_mem_nhds _ (by positivity)
      have hv_half : ∀ᶠ k in Filter.atTop, v k i ∈ Metric.ball (u i) (u i / 2) := (hv i) hball
      -- Eventually each coordinate lies within half its limiting value, so it stays above half.
      filter_upwards [hv_half] with k hk
      have hk' : |v k i - u i| < u i / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hk
      have hk_left : -(u i / 2) < v k i - u i := (abs_lt.mp hk').1
      have hhalf : u i / 2 ≤ v k i := by
        linarith
      linarith
  have hfinite :
      ∀ s : Finset (Fin m), ∀ᶠ k in Filter.atTop, ∀ i ∈ s, 0 ≤ v k i - (1 / 2 : ℝ) * u i := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact Filter.Eventually.of_forall (by simp)
    · intro a s ha hs
      filter_upwards [hcoord a, hs] with k hka hks i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hka
      · exact hks i hi'
  -- Reassemble the coordinatewise inequalities into eventual membership of the orthant.
  filter_upwards [hfinite Finset.univ] with k hk
  exact fun i => by
    simpa [Pi.sub_apply] using hk i (by simp)

/-- Nonnegative preimages of a convergent image sequence with diverging norms admit
a normalized subsequence converging to a nonnegative unit vector in the kernel. -/
private theorem existsNormalizedKernelLimit_of_largeNormSubsequence
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {z : Fin n → ℝ} {zSeq : ℕ → Fin n → ℝ} {ySeq : ℕ → Fin m → ℝ}
    (hzSeq : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hySeq_nonneg : ∀ k, ySeq k ∈ Set.Ici (0 : Fin m → ℝ))
    (hySeq_map : ∀ k, f (ySeq k) = zSeq k)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hφ_large : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖ySeq (φ k)‖) :
    ∃ u : Fin m → ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun k ↦ ‖ySeq (φ (ψ k))‖⁻¹ • ySeq (φ (ψ k))) Filter.atTop (nhds u) ∧
      u ∈ Set.Ici (0 : Fin m → ℝ) ∧ f u = 0 ∧ ‖u‖ = 1 := by
  let uSeq : ℕ → Fin m → ℝ := fun k ↦ ‖ySeq (φ k)‖⁻¹ • ySeq (φ k)
  have huSeq_nonneg : ∀ k, uSeq k ∈ Set.Ici (0 : Fin m → ℝ) := by
    intro k i
    -- Normalization preserves coordinatewise nonnegativity because the scale is nonnegative.
    simpa [uSeq, Pi.smul_apply] using
      mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hySeq_nonneg (φ k) i)
  have huSeq_norm : ∀ k, ‖uSeq k‖ = 1 := by
    intro k
    have hpos : 0 < ‖ySeq (φ k)‖ := by
      have hk : 0 < (k : ℝ) + 1 := by positivity
      exact lt_of_lt_of_le hk (hφ_large k)
    -- The chosen lower bound keeps the normalization denominator away from zero.
    calc
      ‖uSeq k‖ = |‖ySeq (φ k)‖⁻¹| * ‖ySeq (φ k)‖ := by
        dsimp [uSeq]
        rw [norm_smul, Real.norm_eq_abs]
      _ = ‖ySeq (φ k)‖⁻¹ * ‖ySeq (φ k)‖ := by
        rw [abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have huSeq_ball : ∀ k, uSeq k ∈ Metric.closedBall 0 1 := by
    intro k
    -- Unit-norm normalization places the sequence in a compact closed ball.
    simp [Metric.mem_closedBall, dist_eq_norm, huSeq_norm k]
  obtain ⟨u, hu_ball, ψ, hψ, hψ_tendsto⟩ :=
    IsCompact.tendsto_subseq (isCompact_closedBall (0 : Fin m → ℝ) 1) huSeq_ball
  have hu_nonneg : u ∈ Set.Ici (0 : Fin m → ℝ) := by
    -- Closedness of the orthant passes nonnegativity to the subsequential limit.
    apply isClosed_Ici.mem_of_tendsto hψ_tendsto
    exact Filter.Eventually.of_forall fun k ↦ huSeq_nonneg (ψ k)
  have hu_norm : ‖u‖ = 1 := by
    have hnorm_tendsto :
        Filter.Tendsto (fun k ↦ ‖uSeq (ψ k)‖) Filter.atTop (nhds ‖u‖) :=
      continuous_norm.continuousAt.tendsto.comp hψ_tendsto
    have hconst_tendsto :
        Filter.Tendsto (fun k ↦ ‖uSeq (ψ k)‖) Filter.atTop (nhds (1 : ℝ)) := by
      simpa [huSeq_norm] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ))
        Filter.atTop (nhds (1 : ℝ)))
    exact (tendsto_nhds_unique hconst_tendsto hnorm_tendsto).symm
  have hnorm_atTop :
      Filter.Tendsto (fun k ↦ ‖ySeq (φ (ψ k))‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    have hk : (k : ℝ) ≤ (ψ k : ℝ) := by
      exact_mod_cast hψ.id_le k
    have hlarge := hφ_large (ψ k)
    linarith
  have hinv_tendsto_zero :
      Filter.Tendsto (fun k ↦ ‖ySeq (φ (ψ k))‖⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    hnorm_atTop.inv_tendsto_atTop
  have hχ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hz_subseq :
      Filter.Tendsto (fun k ↦ zSeq (φ (ψ k))) Filter.atTop (nhds z) :=
    hzSeq.comp hχ.tendsto_atTop
  have hfuSeq_tendsto_zero :
      Filter.Tendsto (fun k ↦ f (uSeq (ψ k))) Filter.atTop (nhds (0 : Fin n → ℝ)) := by
    -- Mapping the normalized sequence turns it into a vanishing scalar multiple of the convergent
    -- image sequence.
    simpa [uSeq, hySeq_map, LinearMap.map_smul] using hinv_tendsto_zero.smul hz_subseq
  have hf_tendsto :
      Filter.Tendsto (fun k ↦ f (uSeq (ψ k))) Filter.atTop (nhds (f u)) := by
    exact (LinearMap.continuous_of_finiteDimensional f).continuousAt.tendsto.comp hψ_tendsto
  have hu_kernel : f u = 0 := tendsto_nhds_unique hf_tendsto hfuSeq_tendsto_zero
  exact ⟨u, ψ, hψ, by simpa [uSeq] using! hψ_tendsto, hu_nonneg, hu_kernel, hu_norm⟩

/-- A sequence converging to a unit vector eventually has distance less than one
from half that vector. -/
private theorem eventually_norm_sub_half_lt_one
    {u : Fin m → ℝ} {v : ℕ → Fin m → ℝ}
    (hv : Filter.Tendsto v Filter.atTop (nhds u))
    (hu_norm : ‖u‖ = 1) :
    ∀ᶠ k in Filter.atTop, ‖v k - (1 / 2 : ℝ) • u‖ < 1 := by
  have hnorm_tendsto :
      Filter.Tendsto (fun k ↦ ‖v k - (1 / 2 : ℝ) • u‖) Filter.atTop
        (nhds ‖u - (1 / 2 : ℝ) • u‖) := by
    exact continuous_norm.continuousAt.tendsto.comp (hv.sub tendsto_const_nhds)
  have hhalf : u - (1 / 2 : ℝ) • u = (1 / 2 : ℝ) • u := by
    ext i
    simp [Pi.sub_apply]
    ring
  have hlt : ‖u - (1 / 2 : ℝ) • u‖ < 1 := by
    rw [hhalf, norm_smul, hu_norm]
    norm_num
  exact hnorm_tendsto (Iio_mem_nhds hlt)

/-- A convergent image sequence with bounded nonnegative preimages has a
nonnegative preimage of its limit. -/
theorem boundedPreimages_hasLimitPreimage
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {z : Fin n → ℝ} {zSeq : ℕ → Fin n → ℝ} {ySeq : ℕ → Fin m → ℝ}
    (hzSeq : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hySeq_nonneg : ∀ k, ySeq k ∈ Set.Ici (0 : Fin m → ℝ))
    (hySeq_map : ∀ k, f (ySeq k) = zSeq k)
    (hySeq_bounded : Bornology.IsBounded (Set.range ySeq)) :
    ∃ y ∈ Set.Ici (0 : Fin m → ℝ), f y = z := by
  obtain ⟨R, hR⟩ := hySeq_bounded.subset_closedBall (0 : Fin m → ℝ)
  have hySeq_ball : ∀ k, ySeq k ∈ Metric.closedBall 0 R := by
    intro k
    exact hR ⟨k, rfl⟩
  obtain ⟨y, hy_ball, φ, hφ, hφy⟩ :=
    IsCompact.tendsto_subseq (isCompact_closedBall (0 : Fin m → ℝ) R) hySeq_ball
  have hy_nonneg : y ∈ Set.Ici (0 : Fin m → ℝ) := by
    -- Closedness of the orthant keeps the subsequential limit nonnegative.
    apply isClosed_Ici.mem_of_tendsto hφy
    exact Filter.Eventually.of_forall fun k => hySeq_nonneg (φ k)
  have hfcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hφy' : Filter.Tendsto (fun k ↦ ySeq (φ k)) Filter.atTop (nhds y) := hφy
  have hmap_subseq :
      Filter.Tendsto (fun k ↦ f (ySeq (φ k))) Filter.atTop (nhds (f y)) := by
    exact hfcont.continuousAt.tendsto.comp hφy'
  have hz_subseq : Filter.Tendsto (fun k ↦ zSeq (φ k)) Filter.atTop (nhds z) := by
    exact hzSeq.comp hφ.tendsto_atTop
  have hy_map : f y = z := by
    -- The subsequence converges both through `f` and through the prescribed image equation.
    apply tendsto_nhds_unique hmap_subseq
    simpa [hySeq_map] using hz_subseq
  exact ⟨y, hy_nonneg, hy_map⟩

/-- Minimum-norm nonnegative preimages of a convergent image sequence form a
bounded sequence. -/
theorem minimalNormPreimageSequenceBounded
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {z : Fin n → ℝ} {zSeq : ℕ → Fin n → ℝ} {ySeq : ℕ → Fin m → ℝ}
    (hzSeq : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hySeq_nonneg : ∀ k, ySeq k ∈ Set.Ici (0 : Fin m → ℝ))
    (hySeq_map : ∀ k, f (ySeq k) = zSeq k)
    (hySeq_min :
      ∀ k, ∀ y' ∈ Set.Ici (0 : Fin m → ℝ), f y' = zSeq k → ‖ySeq k‖ ≤ ‖y'‖) :
    Bornology.IsBounded (Set.range ySeq) := by
  classical
  by_contra hy_unbounded
  obtain ⟨φ, hφ, hφ_large⟩ :=
    exists_strictMono_norm_ge_of_unbounded hy_unbounded
  obtain ⟨u, ψ, hψ, hnorm_tendsto, hu_nonneg, hu_kernel, hu_norm⟩ :=
    existsNormalizedKernelLimit_of_largeNormSubsequence
      f hzSeq hySeq_nonneg hySeq_map φ hφ hφ_large
  let χ : ℕ → ℕ := φ ∘ ψ
  let normalized : ℕ → Fin m → ℝ := fun k ↦ ‖ySeq (χ k)‖⁻¹ • ySeq (χ k)
  let competitor : ℕ → Fin m → ℝ := fun k ↦ ySeq (χ k) - (‖ySeq (χ k)‖ / 2) • u
  have hnormalized_tendsto :
      Filter.Tendsto normalized Filter.atTop (nhds u) := by
    simpa [normalized, χ, Function.comp] using hnorm_tendsto
  have hnormalized_nonneg : ∀ k, normalized k ∈ Set.Ici (0 : Fin m → ℝ) := by
    intro k i
    -- The normalized subsequence stays in the orthant because the scale is nonnegative.
    simpa [normalized, χ, Pi.smul_apply] using
      mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hySeq_nonneg (χ k) i)
  have hEventually_nonneg :
      ∀ᶠ k in Filter.atTop, normalized k - (1 / 2 : ℝ) • u ∈ Set.Ici (0 : Fin m → ℝ) :=
    eventually_sub_half_limit_mem_Ici hnormalized_tendsto hu_nonneg hnormalized_nonneg
  have hcompetitor_eq :
      ∀ k, competitor k = ‖ySeq (χ k)‖ • (normalized k - (1 / 2 : ℝ) • u) := by
    intro k
    have hpos : 0 < ‖ySeq (χ k)‖ := by
      have hk : 0 < (ψ k : ℝ) + 1 := by positivity
      exact lt_of_lt_of_le hk (hφ_large (ψ k))
    -- Rewrite the competitor as a positive scalar multiple of the normalized half-step.
    calc
      competitor k =
          ‖ySeq (χ k)‖ • normalized k - ‖ySeq (χ k)‖ • ((1 / 2 : ℝ) • u) := by
        dsimp [competitor]
        dsimp [normalized]
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, smul_smul]
        simp [χ, div_eq_mul_inv, mul_comm]
      _ = ‖ySeq (χ k)‖ • (normalized k - (1 / 2 : ℝ) • u) := by
        rw [smul_sub]
  have hEventually_competitor_nonneg :
      ∀ᶠ k in Filter.atTop, competitor k ∈ Set.Ici (0 : Fin m → ℝ) := by
    filter_upwards [hEventually_nonneg] with k hk i
    -- Multiplying an eventually nonnegative vector by a nonnegative norm keeps it feasible.
    have hscaled :
        ‖ySeq (χ k)‖ • (normalized k - (1 / 2 : ℝ) • u) ∈ Set.Ici (0 : Fin m → ℝ) := by
      exact fun j ↦ mul_nonneg (norm_nonneg _) (hk j)
    simpa [hcompetitor_eq k] using hscaled i
  have hEventually_norm_lt_one :
      ∀ᶠ k in Filter.atTop, ‖normalized k - (1 / 2 : ℝ) • u‖ < 1 :=
    eventually_norm_sub_half_lt_one hnormalized_tendsto hu_norm
  have hEventually_norm_drop :
      ∀ᶠ k in Filter.atTop, ‖competitor k‖ < ‖ySeq (χ k)‖ := by
    filter_upwards [hEventually_norm_lt_one] with k hk
    have hpos : 0 < ‖ySeq (χ k)‖ := by
      have hk' : 0 < (ψ k : ℝ) + 1 := by positivity
      exact lt_of_lt_of_le hk' (hφ_large (ψ k))
    -- The half-step reduces the norm by a factor strictly smaller than `1`.
    rw [hcompetitor_eq k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa using mul_lt_mul_of_pos_left hk hpos
  have hcompetitor_map : ∀ k, f (competitor k) = zSeq (χ k) := by
    intro k
    -- The extracted limit lies in the kernel, so the competitor stays in the same fiber.
    calc
      f (competitor k) = f (ySeq (χ k)) - f ((‖ySeq (χ k)‖ / 2) • u) := by
        dsimp [competitor]
        rw [LinearMap.map_sub]
      _ = zSeq (χ k) - (‖ySeq (χ k)‖ / 2) • f u := by
        rw [hySeq_map, LinearMap.map_smul]
      _ = zSeq (χ k) := by simp [hu_kernel]
  have hFalse : ∀ᶠ k : ℕ in Filter.atTop, False := by
    filter_upwards [hEventually_competitor_nonneg, hEventually_norm_drop] with
      (k : ℕ) hk_nonneg hk_drop
    have hk_min : ‖ySeq (χ k)‖ ≤ ‖competitor k‖ :=
      hySeq_min (χ k) (competitor k) hk_nonneg (hcompetitor_map k)
    linarith
  rw [Filter.eventually_atTop] at hFalse
  rcases hFalse with ⟨a, ha⟩
  exact (ha a le_rfl).elim

/-- The image of a finite-dimensional nonnegative orthant under a real linear map
is closed. -/
theorem isClosed_image
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    IsClosed (f '' Set.Ici (0 : Fin m → ℝ)) := by
  apply closure_subset_iff_isClosed.mp
  intro z hz
  obtain ⟨zSeq, hzSeq_mem, hzSeq_tendsto⟩ := mem_closure_iff_seq_limit.mp hz
  choose ySeq hySeq_nonneg hySeq_map hySeq_min using
    fun k ↦ exists_minNorm_preimage f (hzSeq_mem k)
  have hySeq_bounded :
      Bornology.IsBounded (Set.range ySeq) :=
    minimalNormPreimageSequenceBounded f hzSeq_tendsto hySeq_nonneg hySeq_map hySeq_min
  rcases
      boundedPreimages_hasLimitPreimage f hzSeq_tendsto hySeq_nonneg hySeq_map
        hySeq_bounded with
    ⟨y, hy_nonneg, hy_map⟩
  -- The bounded minimal-preimage machinery produces an actual nonnegative preimage of `z`.
  exact ⟨y, hy_nonneg, hy_map⟩

end NonnegativeOrthant
