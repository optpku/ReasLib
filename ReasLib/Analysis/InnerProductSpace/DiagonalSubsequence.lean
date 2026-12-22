/-
Copyright (c) 2025 Yifan Bai, Yantao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yifan Bai, Yantao Li
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Real

/-!
# Diagonal subsequences in real inner product spaces

A bounded sequence is refined successively so that its diagonal subsequence converges
in inner products against each test vector. If the tests have dense range, the limits
against arbitrary vectors define a continuous linear functional.
-/

public section

open Metric Filter
open scoped RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A strictly increasing index map and a limit of the resulting inner products with `f m`. -/
structure convergent_Subseq (x : ℕ → H) (f : ℕ → H) (m : ℕ) where
  φ : ℕ → ℕ
  monotone' : StrictMono φ
  lim : ℝ
  convergent : Tendsto (fun n => ⟪f m, x (φ n)⟫) atTop (𝓝 lim)

/-- A norm-bounded sequence has a subsequence whose inner products with `f m` converge. -/
lemma extract_subseq' (x : ℕ → H) (hx : Bornology.IsBounded <| Set.range fun n => ‖x n‖)
    (f : ℕ → H) (m : ℕ) :
    Nonempty <| convergent_Subseq x f m := by
  obtain ⟨R, hR⟩ := hx.subset_closedBall 0
  have hnorm : ∀ n, ‖x n‖ ≤ R := by
    intro n; have hxmem : ‖x n‖ ∈ Set.range fun n => ‖x n‖ := ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hR hxmem)
  set y : ℕ → ℝ := fun n => ⟪f m, x n⟫; set B : ℝ := ‖f m‖ * R
  have hy_bounds : ∀ n, |y n| ≤ B := by
    intro n
    calc
      _ ≤ ‖f m‖ * ‖x n‖ := abs_real_inner_le_norm (f m) (x n)
      _ ≤ ‖f m‖ * R := mul_le_mul_of_nonneg_left (hnorm n) (norm_nonneg _)
      _ = B := rfl
  have hLower : BddBelow (Set.range y) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (abs_le.mp (hy_bounds n)).1
  have hUpper : BddAbove (Set.range y) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (abs_le.mp (hy_bounds n)).2
  obtain ⟨φ, hφ, hlim⟩ :=
    (MapClusterPt.limsup hLower.isBoundedUnder_of_range.isCoboundedUnder_le
      hUpper.isBoundedUnder_of_range).tendsto_subseq
  exact ⟨⟨φ, hφ, limsup y atTop, hlim⟩⟩

/-- Select a strictly increasing subsequence on which the inner products with `f m` converge. -/
@[expose] noncomputable def convergent_Subseq.extract (x : ℕ → H)
    (hx : Bornology.IsBounded <| Set.range fun n => ‖x n‖)
    (f : ℕ → H) (m : ℕ) : convergent_Subseq x f m :=
  Classical.choice (extract_subseq' x hx f m)

omit [InnerProductSpace ℝ H] in
/-- Reindexing a sequence with bounded norm range preserves boundedness of the norm range. -/
lemma bdd_subseq_bdd (x : ℕ → H) (hx : Bornology.IsBounded <| Set.range fun n => ‖x n‖)
  (φ : ℕ → ℕ) :
  Bornology.IsBounded <| Set.range fun n => ‖(x ∘ φ) n‖ := by
  refine hx.subset ?_; intro y hy; rcases hy with ⟨n, rfl⟩; exact ⟨φ n, rfl⟩

/-- A stage of subsequence selection, recording the new index map, the cumulative
index map, boundedness, and convergence against the stage’s test vector. -/
structure subseq_x (x : ℕ → H) where
  phi_comp : ℕ → ℕ     -- φ1 ∘ φ2 ∘ ... ∘ φm
  φ : ℕ → ℕ            -- φm
  hφ : StrictMono φ    -- φm strict mono
  hbb : Bornology.IsBounded <| Set.range (fun n => ‖(x ∘ phi_comp) n‖)  -- x ∘ phi_comp 有界
  lim : ℝ
  fm : H
  hlim : Tendsto (fun n => ⟪fm, (x ∘ phi_comp) n⟫) atTop (𝓝 lim)

/-- The sequence obtained by applying a stage’s cumulative index map to `x`. -/
@[expose] def subseq_x.xφ (x : ℕ → H) (s : subseq_x x) : ℕ → H := x ∘ s.phi_comp

/-- Recursively refine a bounded sequence using `f 0` at the initial stage
and `f (m + 1)` at each successor stage. -/
@[expose] noncomputable def xφ (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) : ℕ → subseq_x x
| 0 =>
  let h := convergent_Subseq.extract x hx f 0
  ⟨h.φ, h.φ, h.monotone', bdd_subseq_bdd x hx h.φ, h.lim, f 0, h.convergent⟩
| m + 1 =>
  let prev := xφ x hx f m
  let h := convergent_Subseq.extract prev.xφ prev.hbb f (m + 1)
  ⟨prev.phi_comp ∘ h.φ, h.φ, h.monotone', bdd_subseq_bdd prev.xφ prev.hbb h.φ,
    h.lim, f (m + 1), h.convergent⟩

/-- The cumulative index map at stage `m + 1` is the composition of the cumulative
index map at stage `m` with the newly selected index map. -/
lemma phi_comp_eq (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (m : ℕ) :
  (xφ x hx f (m+1)).phi_comp = ((xφ x hx f m).phi_comp) ∘ ((xφ x hx f (m+1)).φ) :=
  match m with
  | 0 => rfl
  | (_ + 1) => rfl

/-- The newly selected index map at every stage is strictly monotone. -/
lemma phim_mono (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (m : ℕ) :
  StrictMono (xφ x hx f m).φ := (xφ x hx f m).hφ

/-- The diagonal index map evaluates the cumulative index map of stage `n` at `n`. -/
@[expose] noncomputable def phi_diag (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H)
  : ℕ → ℕ := fun (n:ℕ) => (xφ x hx f n).phi_comp n

/-- The cumulative index map at every stage is strictly monotone. -/
lemma StrictMono_phi_comp (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H) (m : ℕ)
  : StrictMono (xφ x hx f m).phi_comp := by
  induction m with
  | zero => exact (xφ x hx f 0).hφ
  | succ k hk => rw [phi_comp_eq]; apply StrictMono.comp hk <| phim_mono x hx f (k + 1)

/-- The diagonal index map is strictly monotone. -/
lemma StrictMono_phi_diag (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H)
  : StrictMono <| phi_diag x hx f := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  simp only [phi_diag]
  rw [phi_comp_eq x hx f n]
  have h : n < (xφ x hx f (n + 1)).φ (n + 1) := by
    exact (Nat.lt_succ_self n).trans_le ((phim_mono x hx f (n + 1)).id_le (n + 1))
  exact StrictMono_phi_comp x hx f n h


omit [InnerProductSpace ℝ H] in
/-- A sequence with bounded norm range admits a strictly positive uniform norm bound. -/
lemma bdd_iff_exist_bound (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) :
  ∃ M > 0, ∀ n, ‖x n‖ ≤ M := by
  obtain ⟨R, hR⟩ := hx.subset_closedBall 0
  refine ⟨max 1 R, (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  intro n; have hx_mem : ‖x n‖ ∈ Set.range fun n => ‖x n‖ := ⟨n, rfl⟩
  have hx_dist : dist (‖x n‖) 0 ≤ R := by simpa [Metric.closedBall] using hR hx_mem
  have hx_le : ‖x n‖ ≤ R := by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hx_dist
  exact hx_le.trans (le_max_right _ _)

/-- The diagonal subsequence admits a strictly positive uniform norm bound. -/
lemma upperbdd_phi_diag (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H)
  : ∃ M > 0, ∀ n, ‖(x ∘ (phi_diag x hx f)) n‖ ≤ M := by
  have h := bdd_subseq_bdd x hx (phi_diag x hx f)
  exact bdd_iff_exist_bound (x ∘ phi_diag x hx f) h

/-- The inner products of the stage-`m` subsequence with `f m` converge to
the scalar limit recorded at that stage. -/
lemma converge_inner_subseq_fm (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (m : ℕ) :
  Tendsto (fun n => ⟪f m, ((xφ x hx f m).xφ) n⟫) atTop (𝓝 (xφ x hx f m).lim) := by
  match m with
  | 0 => exact (xφ x hx f 0).hlim
  | k + 1 => exact (xφ x hx f (k + 1)).hlim

/-- The range of a successor-stage subsequence lies in the range of its predecessor. -/
lemma xφ_succ_range_subset (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H) (m : ℕ) :
  Set.range (fun k => ((xφ x hx f (m + 1)).xφ) k) ⊆
  Set.range (fun k => ((xφ x hx f m).xφ) k) := by
  intro y hy; rcases hy with ⟨j, rj⟩; rw [← rj]; unfold subseq_x.xφ
  rw [phi_comp_eq x hx f m]
  simp only [Function.comp_apply]
  use ((xφ x hx f (m + 1)).φ) j

/-- The range of the stage-`n` subsequence lies in the range of the stage-`m` subsequence
whenever `m ≤ n`. -/
lemma xφ_range_subset (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H) (m : ℕ) :
  ∀ n ≥ m, Set.range (fun k => ((xφ x hx f n).xφ) k) ⊆
  Set.range (fun k => ((xφ x hx f m).xφ) k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
    | base =>
      rfl
    | succ n' hn' ih =>
      have h_subset := xφ_succ_range_subset x hx f n'
      exact Set.Subset.trans h_subset ih

/-- Every diagonal term at an index `n ≥ m` belongs to the range of the stage-`m` subsequence. -/
lemma phi_diag_in_xφ_image (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H) (m : ℕ) :
  ∀ n ≥ m, x (phi_diag x hx f n) ∈ Set.range (fun k => ((xφ x hx f m).xφ) k) := by
  intro n hn; unfold phi_diag
  have h_in_n_range : x ((xφ x hx f n).phi_comp n) ∈
    Set.range (fun k => ((xφ x hx f n).xφ) k) := by
    unfold subseq_x.xφ; use n; simp
  have h_subset := xφ_range_subset x hx f m n hn
  exact h_subset h_in_n_range

/-- Each term of the stage-`m + 1` subsequence at index `k` appears in the stage-`m`
subsequence at some index `j ≥ k`. -/
lemma xφ_succ_indices_ge (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H) (m : ℕ) :
  ∀ k, ∃ j ≥ k, ((xφ x hx f (m + 1)).xφ) k = ((xφ x hx f m).xφ) j := by
  intro k; unfold subseq_x.xφ; rw [phi_comp_eq x hx f m]
  simp only [Function.comp_apply]
  have h_φ_ge : (xφ x hx f (m + 1)).φ k ≥ k := by
    have h_strict := phim_mono x hx f (m + 1)
    exact h_strict.id_le k
  use (xφ x hx f (m + 1)).φ k, h_φ_ge

/-- If `m ≤ n`, each term of the stage-`n` subsequence at index `k` appears in the
stage-`m` subsequence at some index `j ≥ k`. -/
lemma xφ_indices_ge (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) (f : ℕ → H) (m : ℕ) :
  ∀ n ≥ m, ∀ k, ∃ j ≥ k, ((xφ x hx f n).xφ) k = ((xφ x hx f m).xφ) j := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => intro k; use k, le_refl k
  | succ n' hn' ih =>
    intro k; obtain ⟨j', hj'_ge, hj'_eq⟩ := ih k
    obtain ⟨j'', hj''_ge, hj''_eq⟩ := xφ_succ_indices_ge x hx f n' j'
    have ⟨j'_0, hj'_0_ge, hj'_0_eq⟩ : ∃ j' ≥ k, ((xφ x hx f (n' + 1)).xφ) k
      = ((xφ x hx f n').xφ) j' := xφ_succ_indices_ge x hx f n' k
    obtain ⟨j''_0, hj''_0_ge, hj''_0_eq⟩ := ih j'_0; use j''_0
    constructor
    · linarith
    · calc
        _ = ((xφ x hx f n').xφ) j'_0 := hj'_0_eq
        _ = ((xφ x hx f m).xφ) j''_0 := hj''_0_eq

/-- For every `m`, the inner products of the diagonal subsequence with `f m`
converge to the scalar limit recorded at stage `m`. -/
lemma converge_inner_subseq_fm_phi_diag (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (m : ℕ) :
  Tendsto (fun n => ⟪f m, (x ∘ (phi_diag x hx f)) n⟫) atTop (𝓝 (xφ x hx f m).lim) := by
  have h_in_range := phi_diag_in_xφ_image x hx f m
  -- 步骤2：因此存在 k_n 使得 x (phi_diag x hx f n) = ((xφ x hx f m).xφ) k_n
  have h_exists_k : ∀ n ≥ m, ∃ k ≥ n, x (phi_diag x hx f n) = ((xφ x hx f m).xφ) k := by
    intro n hn; unfold phi_diag
    have ⟨j, hj_ge, hj_eq⟩ := xφ_indices_ge x hx f m n hn n
    have h_xφ_def : ((xφ x hx f n).xφ) n = x ((xφ x hx f n).phi_comp n) := by
      unfold subseq_x.xφ
      simp
    use j, hj_ge
    rw [← h_xφ_def, hj_eq]
  -- 步骤3：定义一个子列索引函数 ψ
  let ψ : ℕ → ℕ := fun n => (h_exists_k (m + n) (by linarith)).choose
  have h_ψ_ge : ∀ n, ψ n ≥ n := by
    intro n
    have : ψ n ≥ m + n := by
      simp only [ge_iff_le] at h_exists_k
      exact (h_exists_k (m + n) (by linarith)).choose_spec.1
    linarith
  -- 步骤4：我们知道 ⟪f m, (x ∘ (phi_diag x hx f)) (m + n)⟫ = ⟪f m, ((xφ x hx f m).xφ) (ψ n)⟫
  have h_eq_xφ : ∀ n, ⟪f m, (x ∘ (phi_diag x hx f)) (m + n)⟫ =
    ⟪f m, ((xφ x hx f m).xφ) (ψ n)⟫ := by
    intro n
    have := (h_exists_k (m + n) (by linarith)).choose_spec
    simp only [ge_iff_le] at this
    exact congrArg (inner ℝ (f m)) this.2
  -- 步骤5：⟪f m, ((xφ x hx f m).xφ) (ψ n)⟫ 是 ⟪f m, ((xφ x hx f m).xφ) k⟫ 的子列
  -- 而 ⟪f m, ((xφ x hx f m).xφ) k⟫ 收敛到 (xφ x hx f m).lim
  have h_base_conv : Tendsto (fun k => ⟪f m, ((xφ x hx f m).xφ) k⟫) atTop
    (𝓝 (xφ x hx f m).lim) := converge_inner_subseq_fm x hx f m
  -- 步骤6：子列也收敛到相同的极限
  have h_subseq_conv : Tendsto (fun n => ⟪f m, ((xφ x hx f m).xφ) (ψ n)⟫) atTop
    (𝓝 (xφ x hx f m).lim) := by
    apply Tendsto.comp h_base_conv ?_
    rw [tendsto_atTop_atTop]
    intro S
    use S
    intro n hn
    specialize h_ψ_ge n
    linarith
  -- 步骤7：通过等式转换回原始序列（从 m 开始的平移）
  have h_shifted : Tendsto (fun n => ⟪f m, (x ∘ (phi_diag x hx f)) (m + n)⟫) atTop
    (𝓝 (xφ x hx f m).lim) := by
    convert h_subseq_conv using 1
    ext n
    exact h_eq_xφ n
  -- 步骤8：原始序列的收敛性等价于平移序列的收敛性
  have h_equiv : Tendsto (fun n => ⟪f m, (x ∘ (phi_diag x hx f)) n⟫) atTop
    (𝓝 (xφ x hx f m).lim) ↔
    Tendsto (fun n => ⟪f m, (x ∘ (phi_diag x hx f)) (m + n)⟫) atTop
    (𝓝 (xφ x hx f m).lim) := by
    constructor
    · intro h; exact h_shifted
    · intro h; rw [Metric.tendsto_atTop]; intro ε hε; rw [Metric.tendsto_atTop] at h_shifted
      obtain ⟨N, hN⟩ := h_shifted ε hε; use N + m; intro n hn; specialize hN (n - m)
      have h_n_ge_m : n ≥ m := by omega
      have : n - m + m = n := by omega
      rw [← this] at hN
      have hN_apply : (n - m) ≥ N := by omega
      simp only [ge_iff_le, Set.mem_range, Function.comp_apply, gt_iff_lt,
        add_tsub_cancel_right] at *
      convert hN hN_apply
      linarith
  exact h_equiv.mpr h_shifted

/-- If the test vectors have dense range, the inner products of the diagonal
subsequence with any vector form a Cauchy sequence. -/
lemma dense_f_forall (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (hf : Dense (Set.range f)) :
  ∀ y : H, CauchySeq (fun n => ⟪y, (x ∘ (phi_diag x hx f)) n⟫) := by
  intro y; simp only [Function.comp_apply, Metric.cauchySeq_iff, gt_iff_lt, ge_iff_le]; intro ε hε
  obtain ⟨M, hM_pos, hM⟩ := bdd_iff_exist_bound (x ∘ phi_diag x hx f)
    (bdd_subseq_bdd x hx (phi_diag x hx f))
  have h_eps_pos : 0 < ε / (3 * M + 1) := by positivity
  have ⟨fk, hfk_in_ball, hfk_in_f⟩ := Metric.dense_iff.mp hf y (ε / (3 * M + 1)) h_eps_pos
  have hfk_eq : ∃ k, fk = f k := by
    obtain ⟨k, hk⟩ := hfk_in_f; use k; rw [hk]
  obtain ⟨k, rfl⟩ := hfk_eq
  have h_fk_conv : Tendsto (fun n => ⟪f k, (x ∘ (phi_diag x hx f)) n⟫) atTop
    (𝓝 (xφ x hx f k).lim) := converge_inner_subseq_fm_phi_diag x hx f k
  have h_fk_cauchy : CauchySeq (fun n => ⟪f k, (x ∘ (phi_diag x hx f)) n⟫) :=
    Tendsto.cauchySeq h_fk_conv
  rw [Metric.cauchySeq_iff] at h_fk_cauchy
  obtain ⟨N, hN⟩ := h_fk_cauchy (ε / 3) (by linarith); use N; intro m hm n hn
  have h_tri : dist ⟪y, (x ∘ (phi_diag x hx f)) m⟫ ⟪y, (x ∘ (phi_diag x hx f)) n⟫
    ≤ dist ⟪y, (x ∘ (phi_diag x hx f)) m⟫ ⟪f k, (x ∘ (phi_diag x hx f)) m⟫
      + dist ⟪f k, (x ∘ (phi_diag x hx f)) m⟫ ⟪f k, (x ∘ (phi_diag x hx f)) n⟫
      + dist ⟪f k, (x ∘ (phi_diag x hx f)) n⟫ ⟪y, (x ∘ (phi_diag x hx f)) n⟫ :=
    by simp only [Function.comp_apply]; exact dist_triangle4 _ _ _ _
  -- 估计第一项：|⟪y - f k, x(φ m)⟫| < ε/3
  have h_term : ∀ m, dist ⟪y, (x ∘ (phi_diag x hx f)) m⟫
    ⟪f k, (x ∘ (phi_diag x hx f)) m⟫ < ε / 3 := by
    intro p; simp only [Function.comp_apply, dist_eq_norm]
    rw [show ⟪y, x (phi_diag x hx f p)⟫ - ⟪f k, x (phi_diag x hx f p)⟫ =
      ⟪y - f k, x (phi_diag x hx f p)⟫ by rw [← inner_sub_left]]
    calc
      _ ≤ ‖y - f k‖ * ‖x (phi_diag x hx f p)‖ := by apply abs_real_inner_le_norm
      _ ≤  (ε / (3 * M + 1)) * M := by
        apply mul_le_mul ?_ (hM p) (norm_nonneg (x (phi_diag x hx f p))) (by linarith)
        · simp only [ball, dist_eq_norm, ← norm_sub_rev, Set.mem_ofPred_eq] at hfk_in_ball ⊢
          calc
            _ = ‖y - f k‖ := by rw [norm_sub_rev]
            _ ≤ ε / (3 * M + 1) := by linarith [hfk_in_ball]
      _ < ε / 3 := by
        rw [div_eq_mul_one_div]; nth_rewrite 2 [div_eq_mul_one_div]; rw [mul_assoc]
        apply mul_lt_mul_of_pos_left
        · field_simp
          linarith
        · exact hε
  have h_term1 := h_term m; have h_term1' := h_term n; rw [dist_comm] at h_term1'
  -- 估计第二项：|⟪f k, x(φ m)⟫ - ⟪f k, x(φ n)⟫| < ε/3
  have h_term2 : dist ⟪f k, (x ∘ (phi_diag x hx f)) m⟫
    ⟪f k, (x ∘ (phi_diag x hx f)) n⟫ < ε / 3 := by
    specialize hN m hm n hn;
    simp only [Function.comp_apply, dist_eq_norm, Real.norm_eq_abs] at hN; exact hN
  -- 综合三项
  calc dist ⟪y, (x ∘ (phi_diag x hx f)) m⟫ ⟪y, (x ∘ (phi_diag x hx f)) n⟫
      ≤ dist ⟪y, (x ∘ (phi_diag x hx f)) m⟫ ⟪f k, (x ∘ (phi_diag x hx f)) m⟫
        + dist ⟪f k, (x ∘ (phi_diag x hx f)) m⟫ ⟪f k, (x ∘ (phi_diag x hx f)) n⟫
        + dist ⟪f k, (x ∘ (phi_diag x hx f)) n⟫ ⟪y, (x ∘ (phi_diag x hx f)) n⟫ := h_tri
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- If the test vectors have dense range, the inner products of the diagonal
subsequence with any vector converge in ℝ. -/
lemma dense_f_forall_exist_lim (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (hf : Dense (Set.range f)) :
  ∀ y : H, ∃ a : ℝ, Tendsto (fun n => ⟪y, (x ∘ (phi_diag x hx f)) n⟫) atTop (nhds a):= by
  intro y; apply cauchySeq_tendsto_of_complete; exact dense_f_forall x hx f hf y

/-- For dense test vectors, assigning to each vector its limiting inner product
along the diagonal subsequence is real-linear. -/
theorem y_linearmap (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (hf : Dense (Set.range f)) :
  IsLinearMap ℝ (fun y => Classical.choose <| dense_f_forall_exist_lim x hx f hf y) where
  map_add := by
    intro a b
    let lima := Classical.choose <| dense_f_forall_exist_lim x hx f hf a
    let limb := Classical.choose <| dense_f_forall_exist_lim x hx f hf b
    let limab := Classical.choose <| dense_f_forall_exist_lim x hx f hf (a+b)
    change limab = lima + limb
    have ha : Tendsto (fun n ↦ ⟪a, (x ∘ (phi_diag x hx f)) n⟫) atTop (𝓝 (lima))
      := Classical.choose_spec (dense_f_forall_exist_lim x hx f hf a)
    have hb : Tendsto (fun n ↦ ⟪b, (x ∘ (phi_diag x hx f)) n⟫) atTop (𝓝 (limb))
      := Classical.choose_spec (dense_f_forall_exist_lim x hx f hf b)
    have hab : Tendsto (fun n ↦ ⟪a + b, (x ∘ (phi_diag x hx f)) n⟫) atTop (𝓝 (limab))
      := Classical.choose_spec (dense_f_forall_exist_lim x hx f hf (a + b))
    have h_add_inner : (fun n ↦ ⟪a + b, (x ∘ (phi_diag x hx f)) n⟫) =
      fun n ↦ ⟪a, (x ∘ (phi_diag x hx f)) n⟫ + ⟪b, (x ∘ (phi_diag x hx f)) n⟫ := by
      ext n; exact inner_add_left a b ((x ∘ (phi_diag x hx f)) n)
    rw [h_add_inner] at hab
    have h_tendsto_add : Tendsto
      (fun n ↦ ⟪a, (x ∘ (phi_diag x hx f)) n⟫ + ⟪b, (x ∘ (phi_diag x hx f)) n⟫)
      atTop (𝓝 (lima + limb)) := Tendsto.add ha hb
    exact tendsto_nhds_unique hab h_tendsto_add
  map_smul := by
    intro c y
    let limy := Classical.choose <| dense_f_forall_exist_lim x hx f hf y
    let limcy := Classical.choose <| dense_f_forall_exist_lim x hx f hf (c • y)
    change limcy = c * limy
    have hy : Tendsto (fun n ↦ ⟪y, (x ∘ (phi_diag x hx f)) n⟫) atTop (𝓝 (limy))
      := Classical.choose_spec (dense_f_forall_exist_lim x hx f hf y)
    have hb : Tendsto (fun n ↦ ⟪c • y, (x ∘ (phi_diag x hx f)) n⟫) atTop (𝓝 (limcy))
      := Classical.choose_spec (dense_f_forall_exist_lim x hx f hf (c • y))
    have h_smul_inner : (fun n ↦ ⟪c • y, (x ∘ (phi_diag x hx f)) n⟫) =
      fun n ↦ c * ⟪y, (x ∘ (phi_diag x hx f)) n⟫ := by
      ext n; exact real_inner_smul_left y ((x ∘ phi_diag x hx f) n) c
    rw [h_smul_inner] at hb
    have h_tendsto_smul : Tendsto
      (fun n ↦ c * ⟪y, (x ∘ (phi_diag x hx f)) n⟫)
      atTop (𝓝 (c * limy)) := by
      exact Tendsto.const_mul c hy
    exact tendsto_nhds_unique hb h_tendsto_smul

/-- If `‖x n‖ ≤ M` and the inner products of `x n` with `y` converge to `a`,
then `|a| ≤ M * ‖y‖`. -/
lemma tendsto_upper_bdd (x : ℕ → H) (M : ℝ)
  (hx : ∀ n, ‖x n‖ ≤ M) (a : ℝ)
  (y : H) (hc : Tendsto (fun n => ⟪y, x n⟫) atTop (nhds a)) :
  |a| ≤ M * ‖y‖ := by
  have hbound : ∀ n, |⟪y, x n⟫| ≤ M * ‖y‖ := by
    intro n
    calc
      _ ≤ ‖y‖ * ‖x n‖ := abs_real_inner_le_norm y (x n)
      _ ≤ ‖y‖ * M := mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)
      _ = M * ‖y‖ := CommMonoid.mul_comm ‖y‖ M
  exact (isClosed_le continuous_abs continuous_const).mem_of_tendsto hc
    (Eventually.of_forall hbound)

/-- For dense test vectors, the limiting inner products along the diagonal
subsequence define a continuous real-linear functional. -/
@[expose] noncomputable def y_StrongDual (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
  (f : ℕ → H) (hf : Dense (Set.range f)) : StrongDual ℝ H where
  toFun := fun y => Classical.choose <| dense_f_forall_exist_lim x hx f hf y
  map_add' := (y_linearmap x hx f hf).1
  map_smul' := (y_linearmap x hx f hf).2
  cont := by
    apply @IsBoundedLinearMap.continuous ℝ H ℝ
    refine { toIsLinearMap := ?_, bound := ?_ }
    · exact y_linearmap x hx f hf
    rcases (upperbdd_phi_diag x hx f) with ⟨M1,hM1,hxn⟩
    use M1, hM1
    intro y
    let limy := Classical.choose <| dense_f_forall_exist_lim x hx f hf y
    change |limy| ≤ M1 * ‖y‖
    have hy : Tendsto (fun n ↦ ⟪y, (x ∘ (phi_diag x hx f)) n⟫) atTop (𝓝 (limy))
      := Classical.choose_spec (dense_f_forall_exist_lim x hx f hf y)
    exact tendsto_upper_bdd (fun n ↦ (x ∘ (phi_diag x hx f)) n) M1 hxn limy y hy

/-- The inner products of the diagonal subsequence with `y` converge to the value of the
limiting continuous linear functional at `y`. -/
theorem tendsto_y_StrongDual_apply (x : ℕ → H)
    (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖))
    (f : ℕ → H) (hf : Dense (Set.range f)) (y : H) :
    Tendsto (fun n => ⟪y, (x ∘ phi_diag x hx f) n⟫) atTop (𝓝 (y_StrongDual x hx f hf y)) :=
  Classical.choose_spec (dense_f_forall_exist_lim x hx f hf y)
