/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ClosedConvexHull
public import ReasLib.Analysis.MetricSpace.Fejer
public import ReasLib.Analysis.InnerProductSpace.Chebyshev
import ReasLib.Analysis.InnerProductSpace.Opial
import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness
import ReasLib.Analysis.MetricSpace.Bounded
public import ReasLib.Analysis.InnerProductSpace.WeakTopology
public import ReasLib.Analysis.Normed.Fejer
public import ReasLib.Topology.Sequences
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fejér monotonicity and convergence in Hilbert spaces

An orthonormal sequence is Fejér monotone with respect to zero. If the
reference set of a Fejér monotone sequence has nonempty interior, a
squared-distance decrease bounds the successive increments and yields
summability of their norms and strong convergence. For a nonempty closed
convex reference set, the sequence of metric projections converges strongly.

A Fejér monotone or uniformly quasi-Fejér monotone sequence converges weakly
to a point in its nonempty reference set when all weak subsequential limits
belong to that set. There are also weak convergence results for sequences
approaching every tail closed convex hull of a quasi-Fejér monotone
sequence and for weighted averages whose individual coefficients tend to
zero, under the corresponding condition on weak subsequential limits.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 5.
-/

public section

open Filter
open scoped BigOperators Topology

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthonormal sequence in a real inner-product space is Fejér monotone with respect to
`{0}`: every term has distance one from zero, so each one-step inequality is an equality. -/
theorem Orthonormal.fejerMonotone_singleton_zero
    (x : ℕ → H) (hx : Orthonormal ℝ x) :
    IsFejerMonotoneWithRespectTo x ({0} : Set H) := by
  intro z hz n
  rw [Set.mem_singleton_iff] at hz
  subst z
  simp [dist_eq_norm, hx.norm_eq_one]

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Set H} {xₙ : ℕ → H}

namespace FejerMonotone

omit [CompleteSpace H] in
/-- Moving from `c` opposite to a normalized direction by a positive distance `ρ < ε`
gives a point in the open ball of radius `ε` centered at `c`, also when the direction is zero. -/
private lemma auxiliary_point_mem_ball {c d : H} {ρ ε : ℝ} (hρ : 0 < ρ) (hρε : ρ < ε) :
    (if ‖d‖ = 0 then c else c - ρ • ‖d‖⁻¹ • d) ∈ Metric.ball c ε := by
  -- Split on whether the direction vanishes; in the nonzero case the displacement has norm `ρ`.
  by_cases hdnorm : ‖d‖ = 0
  · have hε : 0 < ε := lt_trans hρ hρε
    simp [Metric.mem_ball, hdnorm, hε]
  · have hdist :
        dist (if ‖d‖ = 0 then c else c - ρ • ‖d‖⁻¹ • d) c = ρ := by
      calc
        dist (if ‖d‖ = 0 then c else c - ρ • ‖d‖⁻¹ • d) c
            = ‖ρ • ‖d‖⁻¹ • d‖ := by
                rw [dist_eq_norm]
                simp [hdnorm]
        _ = ρ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ.le,
                Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
                inv_mul_cancel₀ hdnorm, mul_one]
    have hdist_lt : dist (if ‖d‖ = 0 then c else c - ρ • ‖d‖⁻¹ • d) c < ε := by
      rw [hdist]
      exact hρε
    simpa [Metric.mem_ball] using hdist_lt

omit [CompleteSpace H] in
/-- If `xₙ` is Fejér monotone with respect to a set containing `Metric.ball c ε` and
`0 < ρ < ε`, then its squared distance to `c` drops by at least
`2 * ρ * ‖xₙ (n + 1) - xₙ n‖` at each step. -/
lemma sq_norm_drop_of_ball_subset (hxₙ : IsFejerMonotoneWithRespectTo xₙ C)
    {c : H} {ρ ε : ℝ} (hball : Metric.ball c ε ⊆ C) (hρ : 0 < ρ) (hρε : ρ < ε) (n : ℕ) :
    2 * ρ * ‖xₙ (n + 1) - xₙ n‖ ≤ ‖xₙ n - c‖ ^ 2 - ‖xₙ (n + 1) - c‖ ^ 2 := by
  let d := xₙ (n + 1) - xₙ n
  let z := if ‖d‖ = 0 then c else c - ρ • ‖d‖⁻¹ • d
  have hz_ball : z ∈ Metric.ball c ε :=
    auxiliary_point_mem_ball (c := c) (d := d) hρ hρε
  have hzC : z ∈ C := hball hz_ball
  have hstep : ‖xₙ (n + 1) - z‖ ≤ ‖xₙ n - z‖ := by
    simpa [dist_eq_norm] using hxₙ.step z hzC n
  have hstep_sq : ‖xₙ (n + 1) - z‖ ^ 2 ≤ ‖xₙ n - z‖ ^ 2 := by
    nlinarith [hstep, norm_nonneg (xₙ (n + 1) - z), norm_nonneg (xₙ n - z)]
  -- The zero increment case is immediate because the two consecutive iterates coincide.
  by_cases hd : d = 0
  · have hsucc : xₙ (n + 1) = xₙ n := by
      simpa [d, sub_eq_zero] using hd
    simp [hsucc]
  · have hdnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    have hz_eq : z = c - ρ • ‖d‖⁻¹ • d := by
      simp [z, d, norm_ne_zero_iff.mpr hd]
    have hsub_sq :
        ‖xₙ n - z‖ ^ 2 =
          ‖xₙ (n + 1) - z‖ ^ 2 - 2 * (inner ℝ (xₙ (n + 1) - z) d) + ‖d‖ ^ 2 := by
      have hnorm := norm_sub_sq_real (xₙ (n + 1) - z) d
      have hrewrite : xₙ n - z = (xₙ (n + 1) - z) - d := by
        simp [d]
      simpa [hrewrite] using hnorm
    have hinner_bound : 2 * (inner ℝ (xₙ (n + 1) - z) d) ≤ ‖d‖ ^ 2 := by
      nlinarith [hstep_sq, hsub_sq]
    have hz_inner :
        inner ℝ (xₙ (n + 1) - z) d =
          inner ℝ (xₙ (n + 1) - c) d + ρ * ‖d‖ := by
      calc
        inner ℝ (xₙ (n + 1) - z) d
            = inner ℝ (xₙ (n + 1) - c + (ρ • ‖d‖⁻¹ • d)) d := by
                rw [hz_eq]
                congr
                abel
        _ = inner ℝ (xₙ (n + 1) - c) d + inner ℝ (ρ • ‖d‖⁻¹ • d) d := by
              rw [inner_add_left]
        _ = inner ℝ (xₙ (n + 1) - c) d + (ρ * ‖d‖⁻¹) * inner ℝ d d := by
              rw [real_inner_smul_left, real_inner_smul_left]
              ring
        _ = inner ℝ (xₙ (n + 1) - c) d + (ρ * ‖d‖⁻¹) * ‖d‖ ^ 2 := by
              rw [real_inner_self_eq_norm_sq]
        _ = inner ℝ (xₙ (n + 1) - c) d + ρ * ‖d‖ := by
              field_simp [hdnorm]
    have hdrop_eq :
        ‖xₙ n - c‖ ^ 2 - ‖xₙ (n + 1) - c‖ ^ 2 =
          -2 * (inner ℝ (xₙ (n + 1) - c) d) + ‖d‖ ^ 2 := by
      have hnorm := norm_sub_sq_real (xₙ (n + 1) - c) d
      have hrewrite : xₙ n - c = (xₙ (n + 1) - c) - d := by
        simp [d]
      nlinarith [show ‖xₙ n - c‖ ^ 2 =
          ‖xₙ (n + 1) - c‖ ^ 2 - 2 * (inner ℝ (xₙ (n + 1) - c) d) + ‖d‖ ^ 2 by
          simpa [hrewrite] using hnorm]
    -- Rewrite the Fejér step into an inner-product bound first, then map it to
    -- the desired drop in `‖xₙ n - c‖ ^ 2` through `norm_sub_sq_real`.
    nlinarith [hinner_bound, hz_inner, hdrop_eq]

omit [CompleteSpace H] in
/-- If `xₙ` is Fejér monotone with respect to a set containing `Metric.ball c ε` and
`0 < ρ < ε`, then every partial sum of its successive increment norms is bounded by
`‖xₙ 0 - c‖ ^ 2 / (2 * ρ)`, by telescoping the squared-distance drops. -/
lemma sum_range_norm_sub_le_of_ball_subset (hxₙ : IsFejerMonotoneWithRespectTo xₙ C)
    {c : H} {ρ ε : ℝ} (hball : Metric.ball c ε ⊆ C) (hρ : 0 < ρ) (hρε : ρ < ε) (N : ℕ) :
    Finset.sum (Finset.range N) (fun i ↦ ‖xₙ (i + 1) - xₙ i‖) ≤ ‖xₙ 0 - c‖ ^ 2 / (2 * ρ) := by
  have hsum_drop :
      2 * ρ * Finset.sum (Finset.range N) (fun i ↦ ‖xₙ (i + 1) - xₙ i‖) ≤
        Finset.sum (Finset.range N) (fun i ↦ ‖xₙ i - c‖ ^ 2 - ‖xₙ (i + 1) - c‖ ^ 2) := by
    -- Sum the one-step descent inequality over the finite range.
    calc
      2 * ρ * Finset.sum (Finset.range N) (fun i ↦ ‖xₙ (i + 1) - xₙ i‖)
          = Finset.sum (Finset.range N) (fun i ↦ 2 * ρ * ‖xₙ (i + 1) - xₙ i‖) := by
              rw [Finset.mul_sum]
      _ ≤ Finset.sum (Finset.range N) (fun i ↦ ‖xₙ i - c‖ ^ 2 - ‖xₙ (i + 1) - c‖ ^ 2) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact sq_norm_drop_of_ball_subset hxₙ hball hρ hρε i
  have htel :
      Finset.sum (Finset.range N) (fun i ↦ ‖xₙ i - c‖ ^ 2 - ‖xₙ (i + 1) - c‖ ^ 2) =
        ‖xₙ 0 - c‖ ^ 2 - ‖xₙ N - c‖ ^ 2 := by
    let a : ℕ → ℝ := fun i ↦ ‖xₙ i - c‖ ^ 2
    have htel_raw := Finset.sum_range_sub a N
    rw [Finset.sum_sub_distrib] at htel_raw
    have htel_swap :
        Finset.sum (Finset.range N) (fun i ↦ a i) -
            Finset.sum (Finset.range N) (fun i ↦ a (i + 1)) =
          a 0 - a N := by
      calc
        Finset.sum (Finset.range N) (fun i ↦ a i) -
            Finset.sum (Finset.range N) (fun i ↦ a (i + 1))
            = -(Finset.sum (Finset.range N) (fun i ↦ a (i + 1)) -
                Finset.sum (Finset.range N) (fun i ↦ a i)) := by
                  ring
        _ = -(a N - a 0) := by rw [htel_raw]
        _ = a 0 - a N := by ring
    calc
      Finset.sum (Finset.range N) (fun i ↦ ‖xₙ i - c‖ ^ 2 - ‖xₙ (i + 1) - c‖ ^ 2)
          = Finset.sum (Finset.range N) (fun i ↦ ‖xₙ i - c‖ ^ 2) -
              Finset.sum (Finset.range N) (fun i ↦ ‖xₙ (i + 1) - c‖ ^ 2) := by
                rw [Finset.sum_sub_distrib]
      _ = a 0 - a N := htel_swap
      _ = ‖xₙ 0 - c‖ ^ 2 - ‖xₙ N - c‖ ^ 2 := by rfl
  have hbound :
      2 * ρ * Finset.sum (Finset.range N) (fun i ↦ ‖xₙ (i + 1) - xₙ i‖) ≤ ‖xₙ 0 - c‖ ^ 2 := by
    -- The telescoped right-hand side is at most the initial squared distance.
    rw [htel] at hsum_drop
    nlinarith [hsum_drop, sq_nonneg (‖xₙ N - c‖)]
  have h2ρ : 0 < 2 * ρ := by positivity
  exact (le_div_iff₀ h2ρ).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hbound)

-- Proof sketch: choose an interior point `c ∈ interior C` and a radius `ρ > 0` with
-- `Metric.ball c ρ ⊆ C`. Apply Fejer monotonicity to the auxiliary points obtained by moving from
-- `c` in the direction opposite to `xₙ₊₁ - xₙ`; the Hilbert-space norm expansion gives a telescopic
-- estimate for `‖xₙ - c‖ ^ 2` that implies `Summable (fun n ↦ ‖xₙ₊₁ - xₙ‖)`. The summability of the
-- increments makes `(xₙ)` Cauchy, and completeness yields strong convergence.
/-- If `C` has nonempty interior and `xₙ` is Fejér monotone with respect to
`C`, then `xₙ` converges strongly in the real Hilbert space and the norms of its successive
increments form a summable series. -/
theorem exists_tendsto_and_summable_norm_sub_of_interior_nonempty
    (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) (hC_int : (interior C).Nonempty) :
    ∃ x : H, Tendsto xₙ atTop (𝓝 x) ∧ Summable (fun n ↦ ‖xₙ (n + 1) - xₙ n‖) := by
  rcases hC_int with ⟨c, hc_int⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc_int) with ⟨ε, hε, hball⟩
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρε : ρ < ε := by
    dsimp [ρ]
    linarith
  have hpartial :
      ∀ N : ℕ, Finset.sum (Finset.range N) (fun i ↦ ‖xₙ (i + 1) - xₙ i‖) ≤
        ‖xₙ 0 - c‖ ^ 2 / (2 * ρ) := by
    -- The interior-point descent estimate gives a uniform bound on all partial sums.
    intro N
    exact sum_range_norm_sub_le_of_ball_subset hxₙ hball hρ hρε N
  have hsummable : Summable (fun n ↦ ‖xₙ (n + 1) - xₙ n‖) :=
    summable_of_sum_range_le (fun n ↦ norm_nonneg _) hpartial
  have hsummable_dist : Summable (fun n ↦ dist (xₙ n) (xₙ (n + 1))) := by
    simpa [dist_eq_norm, norm_sub_rev] using hsummable
  have hcauchy : CauchySeq xₙ :=
    cauchySeq_of_summable_dist hsummable_dist
  -- Completeness upgrades the Cauchy property to strong convergence in `H`.
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x, hx⟩
  exact ⟨x, hx, hsummable⟩

end FejerMonotone

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_sub_tendsto_of_dist_tendsto {x : ℕ → H} {y z : H} {ly lz : ℝ}
    (hy : Tendsto (fun n ↦ dist (x n) y) atTop (𝓝 ly))
    (hz : Tendsto (fun n ↦ dist (x n) z) atTop (𝓝 lz)) :
    ∃ l : ℝ, Tendsto (fun n ↦ inner ℝ (x n) (y - z)) atTop (𝓝 l) := by
  refine ⟨(lz ^ 2 - ly ^ 2 + (‖y‖ ^ 2 - ‖z‖ ^ 2)) / 2, ?_⟩
  -- The difference of squared distances gives the inner-product coordinate.
  have hpolarization :
      (fun n ↦ inner ℝ (x n) (y - z)) =
        fun n ↦ (dist (x n) z ^ 2 - dist (x n) y ^ 2 + (‖y‖ ^ 2 - ‖z‖ ^ 2)) / 2 := by
    funext n
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real (x n) z, norm_sub_sq_real (x n) y,
      inner_sub_right]
    ring
  rw [hpolarization]
  exact (((hz.pow 2).sub (hy.pow 2)).add_const (‖y‖ ^ 2 - ‖z‖ ^ 2)).div_const 2

variable [CompleteSpace H]

/-- A sequence in a real Hilbert space that is Fejér monotone with respect to a nonempty set
`C` converges weakly to a point of `C` if every weak subsequential limit belongs to `C`. -/
theorem IsFejerMonotoneWithRespectTo.exists_tendsto_weakly_of_cluster_mem
    {C : Set H} (hC : C.Nonempty) (x : ℕ → H)
    (hfejer : IsFejerMonotoneWithRespectTo x C)
    (hcluster : ∀ z : H,
      HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H z) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  let u : ℕ → WeakSpace ℝ H := fun n ↦ toWeakSpace ℝ H (x n)
  obtain ⟨r, hr⟩ := (hfejer.isBounded hC).subset_closedBall (0 : H)
  have hu n : u n ∈ (toWeakSpace ℝ H) '' Metric.closedBall (0 : H) r :=
    ⟨x n, hr (Set.mem_range_self n), rfl⟩
  have hcompact := weak_image_closedBall_zero_isSeqCompact (H := H) r
  obtain ⟨w, _, φ, hφ, hw⟩ := hcompact hu
  let z : H := (toWeakSpace ℝ H).symm w
  have hz_image : toWeakSpace ℝ H z = w := (toWeakSpace ℝ H).apply_symm_apply w
  have hz : HasSubsequenceTendstoTo u (toWeakSpace ℝ H z) := by
    rw [hz_image]
    exact ⟨φ, hφ, hw⟩
  have hzC := hcluster z hz
  refine ⟨z, hzC, hcompact.tendsto_of_unique_subsequence_limit hu ?_⟩
  intro v hv
  let y : H := (toWeakSpace ℝ H).symm v
  have hy_image : toWeakSpace ℝ H y = v := (toWeakSpace ℝ H).apply_symm_apply v
  have hy : HasSubsequenceTendstoTo u (toWeakSpace ℝ H y) := by
    rwa [hy_image]
  have hyC := hcluster y hy
  obtain ⟨ly, hly⟩ := FejerMonotone.dist_tendsto hfejer hyC
  obtain ⟨lz, hlz⟩ := FejerMonotone.dist_tendsto hfejer hzC
  obtain ⟨l, hl⟩ := inner_sub_tendsto_of_dist_tendsto hly hlz
  have hcoordinate (a : H) (ha : HasSubsequenceTendstoTo u (toWeakSpace ℝ H a)) :
      inner ℝ a (y - z) = l := by
    obtain ⟨ψ, hψ, hψlim⟩ := ha.exists_subseq_tendsto
    have hweak :
        Tendsto (fun n ↦ inner ℝ (x (ψ n)) (y - z)) atTop (𝓝 (inner ℝ a (y - z))) := by
      simpa only [u, Function.comp_def, LinearEquiv.symm_apply_apply] using
        ((weakSpace_continuous_inner_right (y - z)).tendsto (toWeakSpace ℝ H a)).comp hψlim
    exact tendsto_nhds_unique hweak (hl.comp hψ.tendsto_atTop)
  have hsq : ‖y - z‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hcoordinate y hy, hcoordinate z hz, sub_self]
  have hyz : y = z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [← hy_image, hyz]

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Set H}
variable (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

/-- The squared distance between two projection shadows of a Fejér-monotone sequence
is bounded by the intervening drop in squared distance to the set. -/
private theorem shadow_gap_sq_le_infDist_sq_sub
    (xₙ : ℕ → H) (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) (n m : ℕ) :
    let P := projectionPoint C
      (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex)
    ‖P (xₙ n) - P (xₙ (n + m))‖ ^ 2 ≤
      Metric.infDist (xₙ n) C ^ 2 - Metric.infDist (xₙ (n + m)) C ^ 2 := by
  let hC := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  let pn := projectionPoint C hC (xₙ n)
  let pm := projectionPoint C hC (xₙ (n + m))
  change ‖pn - pm‖ ^ 2 ≤ Metric.infDist (xₙ n) C ^ 2 - Metric.infDist (xₙ (n + m)) C ^ 2
  have hpn := projectionPoint_isBestApproximation C hC (xₙ n)
  have hpm := projectionPoint_isBestApproximation C hC (xₙ (n + m))
  have hfejer : ‖xₙ (n + m) - pn‖ ≤ ‖xₙ n - pn‖ := by
    simpa only [dist_eq_norm] using (hxₙ.dist_antitone_of_mem hpn.1) (Nat.le_add_right n m)
  have hfejer_sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hfejer
  have hpyth := hpm.norm_sq_add_le hC_convex hpn.1
  have hdist_n : ‖xₙ n - pn‖ = Metric.infDist (xₙ n) C := by
    simpa only [dist_eq_norm] using hpn.2
  have hdist_m : ‖xₙ (n + m) - pm‖ = Metric.infDist (xₙ (n + m)) C := by
    simpa only [dist_eq_norm] using hpm.2
  rw [norm_sub_rev pn pm, ← hdist_n, ← hdist_m]
  linarith

/-- If `xₙ` is Fejér monotone with respect to a nonempty closed convex subset `C` of a
real Hilbert space, its sequence of nearest points in `C` converges strongly to a point
of `C`. -/
theorem exists_shadowLimit_of_fejerMonotone
    (xₙ : ℕ → H) (hxₙ : IsFejerMonotoneWithRespectTo xₙ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ projectionPoint C
      (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) (xₙ n))
      atTop (𝓝 z) := by
  let P := projectionPoint C
    (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex)
  change ∃ z ∈ C, Tendsto (fun n ↦ P (xₙ n)) atTop (𝓝 z)
  obtain ⟨l, hl⟩ := hxₙ.infDist_tendsto
  let L := l ^ 2
  have hL := hl.pow 2
  let s : ℕ → ℝ := fun n ↦ Metric.infDist (xₙ n) C ^ 2
  have hs_antitone : Antitone s := by
    intro n m hnm
    dsimp [s]
    exact (sq_le_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).2 (hxₙ.infDist_antitone hnm)
  have hs_lim : Tendsto s atTop (𝓝 L) := by
    exact hL
  have hL_le_s : ∀ N : ℕ, L ≤ s N := by
    intro N
    exact le_of_tendsto_of_tendsto hs_lim tendsto_const_nhds <|
      Filter.eventually_atTop.2 ⟨N, fun m hm ↦ hs_antitone hm⟩
  have hsqrt_lim : Tendsto (fun N ↦ Real.sqrt (s N - L)) atTop (𝓝 0) := by
    have hsub_lim : Tendsto (fun N ↦ s N - L) atTop (𝓝 0) := by
      simpa using hs_lim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ L) atTop (𝓝 L))
    simpa only [Real.sqrt_zero] using hsub_lim.sqrt
  have hcauchy : CauchySeq (fun n ↦ P (xₙ n)) := by
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ Real.sqrt (s N - L)) ?_ hsqrt_lim
    intro n m N hNn hNm
    by_cases hnm : n ≤ m
    · rcases Nat.exists_eq_add_of_le hnm with ⟨k, rfl⟩
      have hgap :
          ‖P (xₙ n) - P (xₙ (n + k))‖ ^ 2 ≤ s n - s (n + k) := by
        simpa [s] using
          shadow_gap_sq_le_infDist_sq_sub hC_nonempty hC_closed hC_convex xₙ hxₙ n k
      have htail_nonneg : 0 ≤ s N - L := sub_nonneg.mpr (hL_le_s N)
      have htail_sq :
          ‖P (xₙ n) - P (xₙ (n + k))‖ ^ 2 ≤ s N - L := by
        have hsNn : s n ≤ s N := hs_antitone hNn
        have hLsm : L ≤ s (n + k) := hL_le_s (n + k)
        nlinarith
      -- Compare the shadow distance with the square root of the tail energy.
      rw [dist_eq_norm]
      nlinarith [htail_sq, Real.sq_sqrt htail_nonneg,
        norm_nonneg (P (xₙ n) - P (xₙ (n + k))), Real.sqrt_nonneg (s N - L)]
    · have hmn : m ≤ n := le_of_not_ge hnm
      rcases Nat.exists_eq_add_of_le hmn with ⟨k, rfl⟩
      have hgap :
          ‖P (xₙ m) - P (xₙ (m + k))‖ ^ 2 ≤ s m - s (m + k) := by
        simpa [s] using
          shadow_gap_sq_le_infDist_sq_sub hC_nonempty hC_closed hC_convex xₙ hxₙ m k
      have htail_nonneg : 0 ≤ s N - L := sub_nonneg.mpr (hL_le_s N)
      have htail_sq :
          ‖P (xₙ m) - P (xₙ (m + k))‖ ^ 2 ≤ s N - L := by
        have hsNm : s m ≤ s N := hs_antitone hNm
        have hLsn : L ≤ s (m + k) := hL_le_s (m + k)
        nlinarith
      -- The symmetric tail estimate yields the same Cauchy bound.
      rw [dist_eq_norm, norm_sub_rev]
      nlinarith [htail_sq, Real.sq_sqrt htail_nonneg,
        norm_nonneg (P (xₙ m) - P (xₙ (m + k))), Real.sqrt_nonneg (s N - L)]
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨z, hz⟩
  have hzC : z ∈ C := by
    exact hC_closed.mem_of_tendsto hz <|
      Filter.Eventually.of_forall fun n ↦
        projectionPoint_mem C
          (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) (xₙ n)
  exact ⟨z, hzC, hz⟩

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Set H} {x : ℕ → H}

/-- A sequence in a real Hilbert space that is uniformly quasi-Fejér monotone with
respect to a nonempty set `C` converges weakly to a point of `C` if every weak
subsequential limit belongs to `C`. -/
theorem UniformQuasiFejerMonotone.exists_tendsto_weakly_of_cluster_mem
    (hquasi : UniformQuasiFejerMonotone C x) (hC : C.Nonempty)
    (hcluster : ∀ z : H,
      HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H z) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  opial_lemma hC x (fun _ hz ↦ hquasi.norm_tendsto hz) hcluster

end

section

open ReasLib.Analysis.Convex

variable {H : Type u} [NormedAddCommGroup H]

/-- A sequence with an eventual uniform norm bound has bounded range, since its finite prefix
is bounded. -/
private lemma bounded_range_of_eventually_norm_le
    {x : ℕ → H} {R : ℝ} (hR : ∀ᶠ n in atTop, ‖x n‖ ≤ R) :
    Bornology.IsBounded (Set.range x) := by
  rw [eventually_atTop] at hR
  rcases hR with ⟨N, hN⟩
  let s₀ : Set H := {y | ∃ n < N, x n = y}
  let s₁ : Set H := Set.range fun n : ℕ ↦ x (n + N)
  have hs₀_finite : s₀.Finite := by
    classical
    have hs₀_eq : s₀ = x '' {n : ℕ | n < N} := by
      ext y
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, hn, rfl⟩
    rw [hs₀_eq]
    exact (Set.finite_lt_nat N).image x
  have hs₁_bounded : Bornology.IsBounded s₁ := by
    refine (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : H) R)).subset ?_
    rintro y ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hN (n + N) (Nat.le_add_left N n)
  have hrange_subset : Set.range x ⊆ s₀ ∪ s₁ := by
    rintro y ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr ⟨n - N, by simp [Nat.sub_add_cancel (Nat.le_of_not_lt hn)]⟩
  exact (hs₀_finite.isBounded.union hs₁_bounded).subset hrange_subset

variable [InnerProductSpace ℝ H]

/-- Boundedness of `range y` propagates to every tail closed convex hull
of `y`. -/
private lemma tailClosedConvexHull_bounded
    {y : ℕ → H} (hy_bounded : Bornology.IsBounded (Set.range y)) (m : ℕ) :
    Bornology.IsBounded (tailClosedConvexHull y m) := by
  rw [tailClosedConvexHull, closedConvexHull_eq_closure_convexHull]
  exact Metric.isBounded_closure_of_isBounded <|
    isBounded_convexHull.mpr (hy_bounded.subset (Set.image_subset_range y _))

omit [InnerProductSpace ℝ H] in
/-- Asymptotic proximity to a bounded nonempty set forces the whole
sequence to be norm-bounded. -/
private lemma bounded_range_of_infDist_tendsto_zero_of_nonempty_bounded
    {x : ℕ → H} {S : Set H} (hS_nonempty : S.Nonempty) (hS_bounded : Bornology.IsBounded S)
    (hdist : Tendsto (fun n ↦ Metric.infDist (x n) S) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range x) := by
  rcases isBounded_iff_forall_norm_le.mp hS_bounded with ⟨R, hR⟩
  have hsmall : ∀ᶠ n in atTop, Metric.infDist (x n) S < 1 := by
    simpa using hdist.eventually (Iio_mem_nhds zero_lt_one)
  have hnorm : ∀ᶠ n in atTop, ‖x n‖ ≤ R + 1 := by
    filter_upwards [hsmall] with n hn
    rcases (Metric.infDist_lt_iff hS_nonempty).mp hn with ⟨y, hyS, hy⟩
    have hyR : ‖y‖ ≤ R := hR _ hyS
    have hxy : ‖x n - y‖ < 1 := by
      simpa [dist_eq_norm] using hy
    -- A nearby point of the bounded set gives the required norm bound.
    calc
      ‖x n‖ = ‖(x n - y) + y‖ := by abel_nf
      _ ≤ ‖x n - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  exact bounded_range_of_eventually_norm_le hnorm

/-- If a closed convex set contains the whole tail of `y`, then it also
contains the corresponding tail closed convex hull. -/
private lemma tailClosedConvexHull_subset_of_tail_mem
    {y : ℕ → H} {Q : Set H} {m : ℕ} (hQ : ∀ n : ℕ, m ≤ n → y n ∈ Q)
    (hQ_convex : Convex ℝ Q) (hQ_closed : IsClosed Q) :
    tailClosedConvexHull y m ⊆ Q := by
  -- Minimality of the closed convex hull closes the tail inclusion.
  refine closedConvexHull_min ?_ hQ_convex hQ_closed
  rintro _ ⟨n, hn, rfl⟩
  exact hQ n hn

/-- If the scalar coordinates of a tail of `yₙ` along `v` lie within `ε` of `ℓ` and `xₙ`
approaches its tail closed convex hull, then the coordinates of `xₙ` eventually lie within
`ε * (‖v‖ + 1)` of `ℓ`. -/
private theorem eventually_inner_deviation_le_of_infDist_tailClosedConvexHull
    {xₙ yₙ : ℕ → H} {m : ℕ} {v : H} {ℓ ε : ℝ} (hε : 0 < ε)
    (hTail :
      ∀ n : ℕ, m ≤ n → inner ℝ (yₙ n) v ∈ Set.Icc (ℓ - ε) (ℓ + ε))
    (hdist :
      Tendsto (fun n ↦ Metric.infDist (xₙ n) (tailClosedConvexHull yₙ m)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, |inner ℝ (xₙ n) v - ℓ| ≤ ε * (‖v‖ + 1) := by
  let Q : Set H := (fun u : H ↦ inner ℝ u v) ⁻¹' Set.Icc (ℓ - ε) (ℓ + ε)
  have hQ_convex : Convex ℝ Q := by
    -- The slab is the preimage of an interval under a continuous linear functional.
    exact (convex_Icc (ℓ - ε) (ℓ + ε)).linear_preimage (innerSLFlip ℝ v).toLinearMap
  have hQ_closed : IsClosed Q :=
    isClosed_Icc.preimage (innerSLFlip ℝ v).continuous
  have htail_subset : tailClosedConvexHull yₙ m ⊆ Q := by
    -- The whole tail lies in the slab, so the tail closed convex hull lies there as well.
    refine tailClosedConvexHull_subset_of_tail_mem ?_ hQ_convex hQ_closed
    intro n hn
    simpa [Q] using hTail n hn
  have htail_nonempty : (tailClosedConvexHull yₙ m).Nonempty := by
    exact ⟨yₙ m, mem_tailClosedConvexHull yₙ le_rfl⟩
  have hsmall :
      ∀ᶠ n in atTop, Metric.infDist (xₙ n) Q < ε := by
    filter_upwards [hdist.eventually (Iio_mem_nhds hε)] with n hn
    exact lt_of_le_of_lt (Metric.infDist_le_infDist_of_subset htail_subset htail_nonempty) hn
  filter_upwards [hsmall] with n hn
  rcases (Metric.infDist_lt_iff (Set.Nonempty.mono htail_subset htail_nonempty)).mp hn with
    ⟨q, hqQ, hqdist⟩
  have hq_abs : |inner ℝ q v - ℓ| ≤ ε := by
    have hqIcc : inner ℝ q v ∈ Set.Icc (ℓ - ε) (ℓ + ε) := by
      simpa [Q] using hqQ
    rcases hqIcc with ⟨hq_lower, hq_upper⟩
    exact abs_le.mpr (by constructor <;> linarith)
  have hsplit :
      inner ℝ (xₙ n) v - ℓ = inner ℝ (xₙ n - q) v + (inner ℝ q v - ℓ) := by
    rw [inner_sub_left]
    ring
  -- Choose a nearby slab point `q`; its scalar coordinate is already within `ε` of `ℓ`.
  calc
    |inner ℝ (xₙ n) v - ℓ| = |inner ℝ (xₙ n - q) v + (inner ℝ q v - ℓ)| := by rw [hsplit]
    _ ≤ |inner ℝ (xₙ n - q) v| + |inner ℝ q v - ℓ| := by
          simpa [Real.norm_eq_abs] using
            (norm_add_le (inner ℝ (xₙ n - q) v) (inner ℝ q v - ℓ))
    _ ≤ ‖xₙ n - q‖ * ‖v‖ + ε := by
          gcongr
          exact abs_real_inner_le_norm _ _
    _ ≤ ε * ‖v‖ + ε := by
          have hnorm_lt : ‖xₙ n - q‖ < ε := by simpa [dist_eq_norm] using hqdist
          exact add_le_add (mul_le_mul_of_nonneg_right (le_of_lt hnorm_lt) (norm_nonneg _)) le_rfl
    _ = ε * (‖v‖ + 1) := by ring

/-- If the scalar coordinates of `yₙ` along `v` eventually enter every slab centered at `ℓ`,
and `xₙ` approaches each fixed tail closed convex hull of `yₙ`, then the coordinates of
`xₙ` along `v` converge to `ℓ`. -/
private theorem tendsto_inner_of_infDist_tailClosedConvexHull
    {xₙ yₙ : ℕ → H} {v : H} {ℓ : ℝ}
    (hslab :
      ∀ ε > 0, ∃ m : ℕ,
        ∀ n : ℕ, m ≤ n → inner ℝ (yₙ n) v ∈ Set.Icc (ℓ - ε) (ℓ + ε))
    (hdist :
      ∀ m : ℕ,
        Tendsto (fun n ↦ Metric.infDist (xₙ n) (tailClosedConvexHull yₙ m)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ inner ℝ (xₙ n) v) atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / (2 * (‖v‖ + 1))
  have hε : 0 < ε := by
    positivity
  rcases hslab ε hε with ⟨m, hm⟩
  have hevent :
      ∀ᶠ n in atTop, |inner ℝ (xₙ n) v - ℓ| ≤ ε * (‖v‖ + 1) :=
    eventually_inner_deviation_le_of_infDist_tailClosedConvexHull hε hm (hdist m)
  rw [eventually_atTop] at hevent
  rcases hevent with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hbound : |inner ℝ (xₙ n) v - ℓ| ≤ ε * (‖v‖ + 1) := hN n hn
  have hconst : 0 < ‖v‖ + 1 := by positivity
  have hmul : ε * (‖v‖ + 1) = δ / 2 := by
    dsimp [ε]
    field_simp [hconst.ne']
  -- Shrinking the slab width by the fixed factor `2 * (‖v‖ + 1)` yields the metric `δ`-estimate.
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hmul ▸ hbound) (by linarith)

variable [CompleteSpace H]

/-- If `yₙ` is quasi-Fejér monotone with respect to a nonempty set `C`, the
distances from `xₙ` to the tail closed convex hulls
`tailClosedConvexHull yₙ m = overline (conv {yₖ | m ≤ k})` tend to `0` for every `m`, and every
weak sequential cluster point of `xₙ` lies in `C`, then `xₙ` converges weakly to a point of `C`.
-/
theorem QuasiFejerMonotone.exists_tendsto_weakly_of_infDist_tailHull
    {C : Set H} (hC : C.Nonempty) (xₙ yₙ : ℕ → H)
    (hyₙ : QuasiFejerMonotone C yₙ)
    (hdist :
      ∀ m : ℕ,
        Tendsto (fun n ↦ Metric.infDist (xₙ n) (tailClosedConvexHull yₙ m)) atTop (𝓝 0))
    (hcluster :
      ∀ z : H,
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (xₙ n)) (toWeakSpace ℝ H z) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (xₙ n)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hy_dist :
      ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖yₙ n - z‖) atTop (𝓝 l) :=
    fun _ hz ↦ hyₙ.norm_tendsto hz
  have hy_bounded : Bornology.IsBounded (Set.range yₙ) := by
    rcases hC with ⟨z, hz⟩
    exact bounded_range_of_convergent_distance_to_point (hy_dist z hz)
  have hx_bounded : Bornology.IsBounded (Set.range xₙ) := by
    -- The bounded tail hull at `m = 0` traps `xₙ` asymptotically in a bounded neighborhood.
    refine bounded_range_of_infDist_tendsto_zero_of_nonempty_bounded
      ⟨yₙ 0, mem_tailClosedConvexHull yₙ le_rfl⟩
      (tailClosedConvexHull_bounded hy_bounded 0)
      (hdist 0)
  have hx_unique :
      ∀ x z : H,
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (xₙ n)) (toWeakSpace ℝ H x) →
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (xₙ n)) (toWeakSpace ℝ H z) →
        x = z := by
    intro x z hx hz
    have hxC : x ∈ C := hcluster x hx
    have hzC : z ∈ C := hcluster z hz
    rcases inner_tendsto_of_tendsto_dist_to_two_points hy_dist hxC hzC with ⟨ℓ, hℓ⟩
    let v : H := x - z
    have hslab :
        ∀ ε > 0, ∃ m : ℕ,
          ∀ n : ℕ, m ≤ n → inner ℝ (yₙ n) v ∈ Set.Icc (ℓ - ε) (ℓ + ε) := by
      intro ε hε
      rcases (Metric.tendsto_atTop.1 (by simpa [v] using hℓ)) ε hε with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      intro n hn
      have hdist_inner : dist (inner ℝ (yₙ n) v) ℓ < ε := hm n hn
      rw [Set.mem_Icc]
      have habs : |inner ℝ (yₙ n) v - ℓ| < ε := by
        simpa [Real.dist_eq] using hdist_inner
      have habs' : -ε ≤ inner ℝ (yₙ n) v - ℓ ∧ inner ℝ (yₙ n) v - ℓ ≤ ε :=
        abs_le.mp (le_of_lt habs)
      constructor <;> linarith
    have hx_inner :
        Tendsto (fun n ↦ inner ℝ (xₙ n) v) atTop (𝓝 ℓ) :=
      tendsto_inner_of_infDist_tailClosedConvexHull hslab hdist
    rcases hx.exists_subseq_tendsto with ⟨φx, hφx, hφx_tendsto⟩
    rcases hz.exists_subseq_tendsto with ⟨φz, hφz, hφz_tendsto⟩
    have hx_limit : inner ℝ x v = ℓ := by
      exact tendsto_nhds_unique
        (by simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
          ((weakSpace_continuous_inner_right v).tendsto (toWeakSpace ℝ H x)).comp hφx_tendsto)
        (hx_inner.comp hφx.tendsto_atTop)
    have hz_limit : inner ℝ z v = ℓ := by
      exact tendsto_nhds_unique
        (by simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
          ((weakSpace_continuous_inner_right v).tendsto (toWeakSpace ℝ H z)).comp hφz_tendsto)
        (hx_inner.comp hφz.tendsto_atTop)
    change inner ℝ x (x - z) = ℓ at hx_limit
    change inner ℝ z (x - z) = ℓ at hz_limit
    have hzero_sq : ‖x - z‖ ^ 2 = 0 := by
      -- Equality of the two scalar limits forces the norm of `x - z` to vanish.
      calc
        ‖x - z‖ ^ 2 = inner ℝ (x - z) (x - z) := by rw [real_inner_self_eq_norm_sq]
        _ = inner ℝ x (x - z) - inner ℝ z (x - z) := by rw [inner_sub_left]
        _ = 0 := by rw [hx_limit, hz_limit, sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq))
  rcases
      (WeakSpace.exists_tendsto_iff_bounded_and_subseq_limits_eq xₙ).2
        ⟨hx_bounded, hx_unique⟩ with
    ⟨z, hz_tendsto⟩
  have hz_cluster :
      HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (xₙ n)) (toWeakSpace ℝ H z) := by
    -- The full convergent sequence already witnesses its weak limit as a cluster point.
    exact ⟨id, strictMono_id, by simpa only [Function.comp_def, id_eq] using hz_tendsto⟩
  exact ⟨z, hcluster z hz_cluster, hz_tendsto⟩

/-- If `y` is quasi-Fejér monotone with respect to a nonempty set `C`, if
`α n k ≥ 0` for `k ≤ n`, `∑_{k=0}^n α n k = 1`, and each fixed coefficient column tends to `0`,
then the weighted averages `∑_{k=0}^n α n k • y k` converge weakly to a point of `C` provided all
of their weak sequential cluster points lie in `C`. -/
theorem QuasiFejerMonotone.exists_tendsto_weakly_weightedAverages
    {C : Set H} {y : ℕ → H} {α : ℕ → ℕ → ℝ}
    (hC : C.Nonempty) (hy : QuasiFejerMonotone C y)
    (hα_nonneg : ∀ n k, k ≤ n → 0 ≤ α n k)
    (hα_sum : ∀ n, Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k) = 1)
    (hα_tendsto : ∀ k, Tendsto (fun n ↦ α n k) atTop (𝓝 0))
    (hcluster :
      ∀ z : H,
        HasSubsequenceTendstoTo
            (fun n ↦
              toWeakSpace ℝ H
                (Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k • y k)))
            (toWeakSpace ℝ H z) →
          z ∈ C) :
    ∃ z ∈ C,
      Tendsto
        (fun n ↦
          toWeakSpace ℝ H
            (Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k • y k)))
        atTop (𝓝 (toWeakSpace ℝ H z)) := by
  let xBar : ℕ → H := fun n ↦ Finset.sum (Finset.range (n + 1)) (fun k ↦ α n k • y k)
  have hy_bounded : Bornology.IsBounded (Set.range y) := by
    rcases hC with ⟨z, hz⟩
    exact bounded_range_of_convergent_distance_to_point (hy.norm_tendsto hz)
  exact QuasiFejerMonotone.exists_tendsto_weakly_of_infDist_tailHull hC xBar y hy
    (tendsto_infDist_weightedAverage_tailClosedConvexHull
      hy_bounded hα_nonneg hα_sum hα_tendsto) hcluster

end
