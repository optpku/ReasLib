/-
Copyright (c) 2025 Yantao Li, Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yantao Li, Yifan Bai
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.Nonexpansive.Definitions
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.Nonexpansive.Properties
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.InnerProductSpace.WeakConverge
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.InnerProductSpace.Closedness
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.InnerProductSpace.Compact
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.Algorithm.Halpern.Basic
import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness
import ReasLib.Analysis.InfiniteProduct
import ReasLib.Analysis.Order.SequenceTails

/-!
The Halpern iteration and the estimates used in its convergence proof.
-/

open Nonexpansive_operator Filter Topology TopologicalSpace

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a Halpern trajectory whose anchor equals its initial point, applying a
nonexpansive map does not increase the distance to a fixed point in the domain,
and every iterate stays within the initial distance of that fixed point. -/
lemma halpern_distance_le_initial
  {D : Set H} {T : H → H} (hT_nonexp : NonexpansiveOn T D) {C : Set H} (hC : C = Fix T ∩ D)
  (alg : Halpern T) (halg_x0 : alg.x0 ∈ D) (halg_x_in_D : ∀ n, alg.x n ∈ D)
  (h_α_range : ∀ n, alg.α n ∈ Set.Ioo 0 1) (coincidence : alg.u = alg.x0) :
  ∀ z ∈ C, ∀ n, ‖T (alg.x n) - z‖ ≤ ‖alg.x n - z‖ ∧ ‖alg.x n - z‖ ≤ ‖alg.x0 - z‖ := by
  have hT_quasinonexp := nonexpansive_quasinonexpansive hT_nonexp
  intro z hzC n
  induction n with
  | zero =>
    constructor
    · have ⟨hz_fix, hz_D⟩ : z ∈ Fix T ∩ D := by convert hzC; exact hC.symm
      rw [alg.initial_value]
      exact hT_quasinonexp halg_x0 ⟨hz_fix, hz_D⟩
    · rw [alg.initial_value]
  | succ k ih =>
    constructor
    · have ⟨hz_fix, hz_D⟩ :z ∈ Fix T ∩ D := by convert hzC; exact hC.symm
      exact hT_quasinonexp (halg_x_in_D (k+1)) ⟨hz_fix, hz_D⟩
    · rw [alg.update]; calc
        _ = ‖alg.α k • (alg.u - z) + (1 - alg.α k) • (T (alg.x k) - z)‖ := by
              congr 1; simp [smul_sub, sub_smul, add_sub, add_comm]
        _ ≤ alg.α k * ‖alg.u - z‖ + (1 - alg.α k) * ‖T (alg.x k) - z‖ := by
              apply norm_add_le_of_le
              · simp only [norm_smul]; gcongr; simp [abs_of_pos (h_α_range k).1]
              · simp only [norm_smul]; gcongr; simp only [Real.norm_eq_abs]
                rw [abs_of_pos (by linarith [(h_α_range k).2])]
        _ ≤ alg.α k * ‖alg.x0 - z‖ + (1 - alg.α k) * ‖alg.x k - z‖ := by
              rw [← coincidence]; gcongr
              · linarith [sub_pos.mpr (h_α_range k).2]
              · exact ih.1
        _ ≤ alg.α k * ‖alg.x0 - z‖ + (1 - alg.α k) * ‖alg.x0 - z‖ := by
              gcongr
              · linarith [sub_pos.mpr (h_α_range k).2]
              · exact ih.2
        _ = ‖alg.x0 - z‖ := by ring

/-- For bounded Halpern iterates in a closed convex set `D` and bounded images
under `T`, there is a subsequence that converges weakly to a point of `D`.
Along the same subsequence, the inner products of `T (alg.x n) - m` with
`alg.u - m` converge to their full limit superior, where `m` minimizes distance
from the anchor to the nonempty closed convex set `C`. -/
lemma halpern_subsequence_weak_convergence [CompleteSpace H]
  {D : Set H} (hD_closed : IsClosed D) (hD_convex : Convex ℝ D) {T : H → H} {C : Set H}
  (hT_fixpoint : C.Nonempty) (alg : Halpern T)
  (halg_x_in_D : ∀ n, alg.x n ∈ D) (h_C_closed_convex : IsClosed C ∧ Convex ℝ C)
  (h_xn_bounded : ∃ M, ∀ n, ‖alg.x n‖ ≤ M) (h_Txn_bounded : ∃ M, ∀ (n : ℕ), ‖T (alg.x n)‖ ≤ M) :
  ∃ (n : ℕ → ℕ) (z : H) (m : H) (q : ℕ → ℝ), (∀ i j, i < j → n i < n j) ∧
    (z ∈ D ∧ WeakConverge (alg.x ∘ n) z) ∧ (m ∈ C ∧ ‖alg.u - m‖ = ⨅ w : C, ‖alg.u - w‖) ∧
      (q = fun n => ⟪T (alg.x n) - m, alg.u - m⟫) ∧
        (Tendsto (q ∘ n) atTop (nhds (limsup q atTop))) := by
  have h_C_closed : IsClosed C := h_C_closed_convex.1
  have h_C_convex : Convex ℝ C := h_C_closed_convex.2
  obtain ⟨m, hm_in_C, hm_proj⟩ :=
    exists_norm_eq_iInf_of_complete_convex hT_fixpoint h_C_closed.isComplete h_C_convex alg.u
  let q : ℕ → ℝ := fun n => ⟪T (alg.x n) - m, alg.u - m⟫; rcases h_Txn_bounded with ⟨M_Tx, hM_Tx⟩
  have hq_bdd : ∃ M : ℝ, ∀ k : ℕ, |q k| ≤ M := by
    use (M_Tx + ‖m‖) * ‖alg.u - m‖; intro k; calc
      _ = |⟪T (alg.x k) - m, alg.u - m⟫| := rfl
      _ = max (⟪T (alg.x k) - m, alg.u - m⟫) (-⟪T (alg.x k) - m, alg.u - m⟫) := rfl
      _ = max (⟪T (alg.x k) - m, alg.u - m⟫) (⟪-(T (alg.x k) - m), alg.u - m⟫) := by
        congr; exact Eq.symm (inner_neg_left (T (alg.x k) - m) (alg.u - m))
      _ ≤ ‖T (alg.x k) - m‖ * ‖alg.u - m‖ := by
        apply max_le (real_inner_le_norm (T (alg.x k) - m) (alg.u - m)) ?_
        calc
          _ ≤ ‖-(T (alg.x k) - m)‖ * ‖alg.u - m‖ :=
            real_inner_le_norm (-(T (alg.x k) - m)) (alg.u - m)
          _ = ‖T (alg.x k) - m‖ * ‖alg.u - m‖ := by rw [norm_neg]
      _ ≤ (‖T (alg.x k)‖ + ‖m‖) * ‖alg.u - m‖ := mul_le_mul_of_nonneg_right
        (norm_sub_le (T (alg.x k)) m) (norm_nonneg _)
      _ ≤ (M_Tx + ‖m‖) * ‖alg.u - m‖ := by
        apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simp only [add_le_add_iff_right]; exact hM_Tx k
  have h_subseq_q : ∃ (k : ℕ → ℕ), StrictMono k ∧
    Tendsto (q ∘ k) atTop (nhds (limsup q atTop)) := by
    obtain ⟨φ, L, h_strict_mono, h_L_eq, h_tendsto⟩ := lim_subsequence_eq_limsup q hq_bdd
    exact ⟨φ, h_strict_mono, by rwa [← h_L_eq]⟩
  obtain ⟨k, h_k_strict_mono, h_k_tendsto⟩ := h_subseq_q
  have h_xk_bounded : ∃ M, ∀ j, ‖alg.x (k j)‖ ≤ M := by
    obtain ⟨M, hM⟩ := h_xn_bounded; exact ⟨M, fun j => hM (k j)⟩
  obtain ⟨l, h_l_strict_mono, z, h_weak⟩ :=
    exists_strictMono_subseq_weakSeqTendsto_of_bounded (f := alg.x ∘ k) h_xk_bounded
  have h_weak_xkl_to_z : WeakConverge (alg.x ∘ k ∘ l) z :=
    weakSeqTendsto_iff.mp h_weak
  have h_z_in_D : z ∈ D := by
    have h_closed : IsSeqClosed ((toWeakSpace ℝ H) '' D) :=
      closed_is_weakly_seq_closed D hD_convex hD_closed
    have h_mem : ∀ j, (toWeakSpace ℝ H) (alg.x (k (l j))) ∈ (toWeakSpace ℝ H) '' D :=
      fun j => Set.mem_image_of_mem (toWeakSpace ℝ H) (halg_x_in_D (k (l j)))
    obtain ⟨y, hy, hyz⟩ := h_closed h_mem h_weak_xkl_to_z
    exact (toWeakSpace ℝ H).injective hyz ▸ hy
  let n : ℕ → ℕ := k ∘ l
  have h_n_strict_mono : ∀ i j, i < j → n i < n j := by
    intro i j hij; unfold n; simp only [Function.comp_apply]
    exact h_k_strict_mono (h_l_strict_mono hij)
  have h_n_tendsto : Tendsto (q ∘ n) atTop (nhds (limsup q atTop)) := by
    have h_comp : (q ∘ n) = (q ∘ k) ∘ l := by funext j; simp only [Function.comp_apply, n]
    rw [h_comp]; apply h_k_tendsto.comp; exact StrictMono.tendsto_atTop h_l_strict_mono
  exact ⟨n, z, m, q, h_n_strict_mono, ⟨h_z_in_D, h_weak_xkl_to_z⟩,
    ⟨hm_in_C, hm_proj⟩, rfl, h_n_tendsto⟩

/-- The limit superior of the inner products of `T (alg.x k) - m` with `alg.u - m`
is nonpositive when `m` minimizes distance from the anchor to the fixed-point set in
`D` and the subsequence attaining that limit superior has vanishing residuals and
converges weakly to a point of the same set. -/
lemma halpern_limsup_inner_le_zero [CompleteSpace H]
  {D : Set H} {T : H → H} {C : Set H} (hC : C = Fix T ∩ D)
  (hC_closed_convex : IsClosed C ∧ Convex ℝ C) (alg : Halpern T) (n : ℕ → ℕ) (z : H)
  (h_z_in_C : z ∈ C) (h_weak_xn_to_z : WeakConverge (alg.x ∘ n) z) (m : H) (hm_in_C : m ∈ C)
  (hm_proj : ‖alg.u - m‖ = ⨅ w : C, ‖alg.u - w‖)
  (h_subseq_x_Tx_limit : Tendsto (fun k => alg.x (n k) - T (alg.x (n k))) atTop (nhds 0))
  (h_n_tendsto : Tendsto (fun k => ⟪T (alg.x (n k)) - m, alg.u - m⟫) atTop
  (nhds (limsup (fun n => ⟪T (alg.x n) - m, alg.u - m⟫) atTop)))
  : limsup (fun k => ⟪(T (alg.x k) - m), (alg.u - m)⟫) atTop ≤ 0 := by
  subst C
  have h_subseq_inner_limit1 : Tendsto
    (fun k => ⟪T (alg.x (n k)) - alg.x (n k), alg.u - m⟫) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at h_subseq_x_Tx_limit ⊢; intro ε ε_pos; let R := ‖alg.u - m‖
      by_cases hR : R = 0
      · use 0; intro k hk; rw [Real.dist_eq]; simp only [sub_zero]
        have h_vec_zero : alg.u - m = 0 := norm_eq_zero.mp hR
        simp [inner_zero_right, h_vec_zero]; linarith
      · have hR_pos : 0 < R := by
          simp only [R]
          exact norm_pos_iff.mpr (by
            intro h_eq; have : ‖alg.u - m‖ = 0 := by simp [h_eq]
            exact hR this)
        obtain ⟨N, hN⟩ := h_subseq_x_Tx_limit (ε / R) (by positivity); use N; intro k hk
        specialize hN k hk; simp only [dist_eq_norm, sub_zero] at hN
        rw [Real.dist_eq]; simp only [sub_zero]; calc
          _ ≤ ‖T (alg.x (n k)) - alg.x (n k)‖ * ‖alg.u - m‖ := by apply abs_real_inner_le_norm
          _ = ‖alg.x (n k) - T (alg.x (n k))‖ * ‖alg.u - m‖ := by congr 1; rw [norm_sub_rev]
          _ < (ε / R) * R := mul_lt_mul_of_pos_right hN hR_pos
          _ = ε := by field_simp [ne_of_gt hR_pos]
  have h_subseq_inner_limit2 : Tendsto (fun k => ⟪alg.x (n k), alg.u - m⟫) atTop
    (nhds ⟪z , alg.u - m⟫) :=
    by rw [weakConverge_iff_inner_converge] at h_weak_xn_to_z; apply h_weak_xn_to_z (alg.u - m)
  have h_subseq_inner_limit3 : Tendsto (fun k => ⟪alg.x (n k) - m, alg.u - m⟫) atTop
    (nhds ⟪z - m, alg.u - m⟫) := by
      by_cases h_eq : alg.u = m
      · simp [h_eq]
      · rw [Metric.tendsto_atTop]at h_subseq_inner_limit2 ⊢; intro ε ε_pos
        obtain ⟨N, hN⟩ := h_subseq_inner_limit2 ε (by positivity); use N; intro k hk
        specialize hN k hk; rw [Real.dist_eq] at hN ⊢; calc
          _ = |⟪alg.x (n k), alg.u - m⟫- ⟪z, alg.u - m⟫| := by
            congr 1; simp [inner_sub_left, inner_sub_left]
          _ < ε := hN
  have h_proj_ineq : ⟪alg.u - m, z - m⟫ ≤ 0 := by
    exact (norm_eq_iInf_iff_real_inner_le_zero hC_closed_convex.2 hm_in_C).mp
      hm_proj z h_z_in_C
  have h_subseq_inner_limit4 : Tendsto (fun k => ⟪ T (alg.x (n k)) - m, alg.u - m⟫) atTop
    (nhds ⟪z - m, alg.u - m⟫) := by
      have h_inner_diff : ∀ k, ⟪ T (alg.x (n k)) - m, alg.u - m⟫ = ⟪ T (alg.x (n k)) -
        alg.x (n k), alg.u - m⟫ + ⟪ alg.x (n k) - m, alg.u - m⟫ := by
        intro k; simp [inner_sub_left, inner_sub_left, inner_sub_left]
      convert Tendsto.add h_subseq_inner_limit1 h_subseq_inner_limit3 using 1
      · funext k; exact h_inner_diff k
      · simp
  have h_limsup_eq : limsup (fun k => ⟪(T (alg.x k) - m), (alg.u - m)⟫) atTop
    = ⟪z - m, alg.u - m⟫ := tendsto_nhds_unique h_n_tendsto h_subseq_inner_limit4
  calc
    _ = ⟪z - m, alg.u - m⟫ := h_limsup_eq
    _ = ⟪alg.u - m, z - m⟫ := real_inner_comm (alg.u - m) (z - m)
    _ ≤ 0 := h_proj_ineq
