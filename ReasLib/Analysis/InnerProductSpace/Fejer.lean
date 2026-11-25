module

public import ReasLib.Analysis.MetricSpace.Fejer
import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness
public import ReasLib.Analysis.InnerProductSpace.WeakTopology
public import ReasLib.Topology.Sequences
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter
open scoped BigOperators Topology

universe u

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
