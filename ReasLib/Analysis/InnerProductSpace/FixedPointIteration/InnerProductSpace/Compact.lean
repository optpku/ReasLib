/-
Copyright (c) 2025 Yifan Bai, Yantao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yifan Bai, Yantao Li
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Dual
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.InnerProductSpace.Closedness
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import ReasLib.Analysis.InnerProductSpace.WeakTopology
import ReasLib.Analysis.InnerProductSpace.DiagonalSubsequence

/-!
Weak compactness and weak subsequence extraction in real Hilbert spaces.
-/
open Metric WeakDual Filter TopologicalSpace
open scoped Topology

section WeaklyCompact

variable {H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set is weakly compact when its image under the canonical map to the weak space is compact. -/
def IsWeaklyCompact (s : Set H) : Prop := IsCompact ((toWeakSpace ℝ H) '' s)

/-- Every weakly compact set in a real inner product space is weakly closed. -/
theorem WeaklyCompact_WeaklyClosed (s : Set H) (h : IsWeaklyCompact s) :
  IsWeaklyClosed s := IsCompact.isClosed h


/-- A map into the weak topology is continuous if its composition with each continuous
real-linear functional is continuous. -/
lemma WeakSpace.continuous_of_continuous_eval
    {X : Type*} [TopologicalSpace X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → WeakSpace ℝ E}
    (hf : ∀ ℓ : E →L[ℝ] ℝ, Continuous fun x => ℓ (f x)) :
    Continuous f := continuous_induced_rng.2 <| continuous_pi_iff.mpr <| fun y => hf y

/-- By Banach–Alaoglu, every norm-closed ball in a real Hilbert space is weakly compact. -/
theorem closed_unit_ball_is_weakly_compact [CompleteSpace H] (x : H) (r : ℝ) :
  IsWeaklyCompact (closedBall x r) := by
  by_cases hr : 0 ≤ r
  · exact WeakSpace.isCompact_image_closedBall hr
  · rw [Metric.closedBall_of_neg (lt_of_not_ge hr)]
    simp [IsWeaklyCompact]

/-- A set is weakly sequentially compact when it is sequentially compact in the weak topology. -/
def IsWeaklySeqCompact (s : Set H) : Prop := IsSeqCompact (X := WeakSpace ℝ H) s

/-- A weak sequential cluster point is a cluster point of the sequence in the weak topology. -/
def IsWeaklySeqClusterPt (p : H) (x : ℕ → H) : Prop :=
  @MapClusterPt (WeakSpace ℝ H) _ ℕ p atTop x

/-- A strictly increasing map from the naturals to the naturals is pointwise at least the identity. -/
lemma StrictMono.nat_id_le
    {φ : ℕ → ℕ} (h_strict : ∀ i j, i < j → φ i < φ j) : ∀ k, φ k ≥ k := by
  have hφ : StrictMono φ := by
    intro i j hij
    exact h_strict i j hij
  exact hφ.id_le

/-- For an absolutely bounded real sequence, every tail contains a term at least
its limit superior minus any positive error. -/
lemma limsup_spec_lower
  (x : ℕ → ℝ) (hx_bdd : ∃ M : ℝ, ∀ k : ℕ, |x k| ≤ M) :
  ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, x n ≥ limsup x atTop - ε := by
  intro ε hε N; by_contra! h_contra
  have h_le: ∀ n ≥ N, x n ≤ limsup x atTop - ε := by intro n hn; specialize h_contra n hn; linarith
  have h_eventually : ∀ᶠ n in atTop, x n ≤ limsup x atTop - ε := by
    rw [eventually_atTop]; exact ⟨N, h_le⟩
  have h_limsup_le : limsup x atTop ≤ limsup x atTop - ε := by
    rw [Filter.limsup_le_iff ?_ ?_]
    · intro y hy; filter_upwards [h_eventually] with n hn; linarith
    · rcases hx_bdd with ⟨M, hM⟩; apply Filter.IsCoboundedUnder.of_frequently_ge ?_
      · exact - M
      · rw [@frequently_atTop]; intro a; use a + 1; simp only [le_add_iff_nonneg_right,
        zero_le, true_and]; specialize hM (a + 1)
        apply abs_le.1 at hM; rcases hM with ⟨hM1, hM2⟩; assumption
    · simp only [IsBoundedUnder, IsBounded, eventually_map, eventually_atTop];
      use (limsup x atTop - ε); use N
  linarith

/-- An absolutely bounded real sequence is eventually at most its limit superior
plus any positive error. -/
lemma limsup_spec_upper
  (x : ℕ → ℝ) (hx_bdd : ∃ M : ℝ, ∀ k : ℕ, |x k| ≤ M) :
  ∀ ε > 0, ∀ᶠ n in atTop, x n ≤ limsup x atTop + ε := by
    set L := limsup x atTop with hL_def
    intro ε hε; rw [Filter.eventually_atTop]; simp only [limsup, limsSup, eventually_map,
      eventually_atTop] at hL_def
    rcases hx_bdd with ⟨M, hM⟩
    have h_set_nonempty : {a | ∃ a_1, ∀ (b : ℕ), a_1 ≤ b → x b ≤ a}.Nonempty := by
      use M; simp only [Set.mem_ofPred_eq]; use 0; simp only [zero_le, forall_const]; intro n;
      have := hM n; apply abs_le.1 at this; exact this.2
    have h_set_bdd_below : BddBelow {a | ∃ a_1, ∀ (b : ℕ), a_1 ≤ b → x b ≤ a} := by
      use -M - 1; intro y hy; simp only [Set.mem_ofPred_eq] at hy;
      by_contra! h_contra; rcases hy with ⟨a, ha⟩
      specialize ha (a + 1); simp at ha
      have contra: x (a + 1) < -M - 1 := by linarith
      specialize hM (a + 1); apply abs_le.1 at hM; rcases hM with ⟨hM1, hM2⟩; linarith
    have h2 : L < L + ε := by linarith
    nth_rewrite 1 [hL_def] at h2
    have ⟨b, ⟨N, hN_bound⟩, hb_lt⟩ : ∃ b ∈ {a | ∃ a_1, ∀ (b : ℕ), a_1 ≤ b → x b ≤ a}, b < L + ε :=
      (csInf_lt_iff h_set_bdd_below h_set_nonempty).mp h2
    use N; intro n hn; specialize hN_bound n hn; linarith

/-- For every positive error, all sufficiently late terms of `1 / (k + 1)` are smaller
than that error. -/
lemma one_div_tendsto_zero
  (ε : ℝ) (hε : ε > 0) : ∃ k₀ : ℕ, ∀ k : ℕ, k ≥ k₀ → 1 / (↑k + 1) < ε := by
  use Nat.ceil (1 / ε); intro k hk
  have hk' : (1 : ℝ) / ε ≤ k := by
    calc
      1 / ε ≤ Nat.ceil (1 / ε) := Nat.le_ceil (1 / ε)
      _ ≤ k := by norm_cast
  have hk_plus_one : (1 : ℝ) / ε < k + 1 := by linarith
  have h_pos_k : 0 < (k : ℝ) + 1 := by norm_cast; omega
  exact (one_div_lt hε h_pos_k).mp hk_plus_one

/-- An absolutely bounded real sequence has a strictly increasing subsequence of
indices along which it converges to its limit superior. -/
theorem lim_subsequence_eq_limsup
  (x : ℕ → ℝ) (hx_bdd : ∃ M : ℝ, ∀ k : ℕ, |x k| ≤ M) :
  ∃ (φ : ℕ → ℕ) (L : ℝ), (∀ m n, m < n → φ m < φ n) ∧ (L = limsup x atTop) ∧
    (Tendsto (x ∘ φ) atTop (𝓝 L)) := by
  set L := limsup x atTop with hL_def
  have h_limsup_spec := limsup_spec_lower x hx_bdd
  have h_limsup_spec' := limsup_spec_upper x hx_bdd
  have ⟨φ, ⟨hφ_mono, h_φ_lower⟩⟩ : ∃ φ : ℕ → ℕ, (∀ m n, m < n → φ m < φ n) ∧
    (∀ k, x (φ k) ≥ L - 1 / (k + 1)) := by
    let find_next (N : ℕ) (ε : ℝ) (hε_pos : 0 < ε) : ℕ := (h_limsup_spec ε hε_pos N).choose
    have h_find_next_ge : ∀ N ε (hε : 0 < ε), find_next N ε hε ≥ N := fun N ε _ =>
      (h_limsup_spec ε (by positivity) N).choose_spec.1
    have h_find_next_value : ∀ N ε (hε : 0 < ε), x (find_next N ε hε) ≥ L - ε := fun N ε _ =>
      (h_limsup_spec ε (by positivity) N).choose_spec.2
    let φ : ℕ → ℕ := fun k => Nat.recOn k (find_next 0 1 (by positivity))
      (fun k' φk' => find_next (φk' + 1) (1 / (k' + 2)) (by positivity))
    use φ
    constructor
    · intro m n hmn; induction n with
      | zero => omega
      | succ n' ih =>
        by_cases hm : m < n'
        · have h_ih := ih hm
          calc _ < φ n' := h_ih
            _ < φ (n' + 1) := by unfold φ; apply h_find_next_ge; positivity
        · push Not at hm; have : m = n' := by omega
          rw [this]; unfold φ
          have : find_next (φ n' + 1) (1 / (n' + 2)) (by positivity) ≥ φ n' + 1 := by
            apply h_find_next_ge; positivity
          exact this
    · intro k; induction k with
      | zero =>
        unfold φ; have h1 : (0 : ℝ) < 1 := by norm_num
        simp only [one_div, Nat.rec_zero, CharP.cast_eq_zero, zero_add, ne_eq, one_ne_zero,
          not_false_eq_true, div_self, ge_iff_le, tsub_le_iff_right]
        exact (OrderedSub.tsub_le_iff_right L 1
          (x (find_next 0 1 Real.zero_lt_one))).mp (h_find_next_value 0 1 h1)
      | succ k' ih =>
        have hε_pos : (0 : ℝ) < 1 / (k' + 2) := by positivity
        have h_value := h_find_next_value (φ (Nat.recOn k' (find_next 0 1
          (by norm_num : 0 < (1 : ℝ))) (fun k'' φk'' => find_next (φk'' + 1)
            (1 / (k'' + 2)) (by positivity))) + 1) (1 / (k' + 2)) hε_pos
        calc
          _ ≥ L - 1 / (k' + 2) := by
            exact h_find_next_value (Nat.rec (find_next 0 1 (by positivity))
                (fun k' φk' ↦find_next (φk' + 1) (1 / (↑k' + 2)) (div_pos (by positivity)
                (by positivity))) k' +1) (1 / (↑k' + 2)) hε_pos
          _ = L - 1 / (↑(k' + 1) + 1) := by norm_num; ring
  use φ, L, hφ_mono, rfl; rw [Metric.tendsto_atTop]; intro ε ε_pos
  obtain ⟨N_up, hN_up⟩ := (eventually_atTop).mp (h_limsup_spec' (ε / 2) (by linarith))
  obtain ⟨k₀, hk₀⟩ := one_div_tendsto_zero ε ε_pos; have h_phi_ge := StrictMono.nat_id_le hφ_mono
  use max N_up k₀; intro k hk
  have hk_up := le_of_max_le_left hk; have hk_k₀ := le_of_max_le_right hk
  have h_upper := hN_up (φ k) (Nat.le_trans hk_up (h_phi_ge k))
  have h_lower := h_φ_lower k; have h_one_div_small := hk₀ k hk_k₀
  rw [dist_eq_norm]; simp only [Function.comp_apply, Real.norm_eq_abs, gt_iff_lt]
  apply abs_lt.2; constructor; repeat linarith

/-- A strictly monotone map on the naturals sends `n + 1` to an index greater than `n`. -/
lemma StrictMono_nge (x : ℕ → ℕ) (hx : StrictMono x) (n : ℕ) : n < x (n + 1) :=
  (Nat.lt_succ_self n).trans_le (hx.id_le (n + 1))

/-- Every sequence with bounded norm range in a separable real Hilbert space has a
weakly convergent subsequence. -/
theorem bounded_seq_has_weakly_converge_subseq_separable [SeparableSpace H]
  [CompleteSpace H] (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) :
  ∃ (a : H), ∃ φ, StrictMono φ ∧ WeakConverge (x ∘ φ) a := by
  rcases exists_countable_dense H with ⟨s, hs1, hs2⟩
  have hsn : s.Nonempty := Dense.nonempty hs2
  rcases Set.Countable.exists_eq_range hs1 hsn with ⟨f, hf⟩
  let φ := phi_diag x hx f
  have hdense : Dense (Set.range f) := by rwa [hf] at hs2
  have sφ := StrictMono_phi_diag x hx f
  obtain ⟨a, ha⟩ := (InnerProductSpace.toDual ℝ H).surjective (y_StrongDual x hx f hdense)
  have xφc : WeakConverge (x ∘ φ) a := by
    refine (weakConverge_iff_inner_converge (x ∘ φ) a).mpr ?_
    intro y
    have h := tendsto_y_StrongDual_apply x hx f hdense y
    rw [← ha, InnerProductSpace.toDual_apply_apply] at h
    simpa only [real_inner_comm y] using h
  exact ⟨a, φ, sφ, xφc⟩

/-- A sequence in `s ⊆ t` has an ambient weakly convergent subsequence if `t` is weakly
sequentially compact. -/
lemma IsWeaklySeqCompact_mono {s t : Set H}
  (x : ℕ → H) (hx : ∀ n : ℕ, x n ∈ s):
  (IsWeaklySeqCompact t) → s ⊆ t → ∃ a, ∃ φ, StrictMono φ ∧ WeakConverge (x ∘ φ) a := by
  intro ht hsub
  unfold IsWeaklySeqCompact at ht
  obtain ⟨a, _, φ, hφ, hconv⟩ :=
    ht (x := (toWeakSpace ℝ H) ∘ x) (fun n => hsub (hx n))
  exact ⟨a, φ, hφ, hconv⟩


/-- A weak subsequential limit point `p` of `x` is the weak limit of a subsequence
selected by a strictly increasing index map. -/
def WeakSubseqLimitPt (p : H) (x : ℕ → H) :=
  ∃ (φ : ℕ → ℕ), StrictMono φ ∧ WeakConverge (x ∘ φ) p


/-- A sequence with bounded norm range in a separable real Hilbert space has a weak
subsequential limit point. -/
theorem bounded_seq_has_WeakSubseqLimitPt_separable [SeparableSpace H]
  [CompleteSpace H] (x : ℕ → H)
  (hx : Bornology.IsBounded <| Set.range (fun n => ‖x n‖)) :
  ∃ (a : H), WeakSubseqLimitPt a x := by
  simp only [WeakSubseqLimitPt]
  exact bounded_seq_has_weakly_converge_subseq_separable x hx


end WeaklyCompact
