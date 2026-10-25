import experiment.«optlib-merge».tests.ImageLiminfRecovery
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.ImageLiminf
section
variable {A : real_liminf} {x : ℝ}

lemma succ_ge_zero (k : ℕ) : 1/(k.succ : ℝ) > 0 :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))

lemma α_Ioc (H : lim_inf A = x) : ∀k : ℕ, ∃N, ∀n ≥ N,
    A.α n ∈ Ioc (x-1/k.succ) x := by
  have hl : Tendsto A.α atTop (𝓝 x) := by simpa only [H] using lim_inf_def A
  intro k
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hl).1 (x-1/k.succ) (sub_lt_self x (succ_ge_zero k)))
  refine ⟨N, fun n hn => ⟨hN n hn, ?_⟩⟩
  have hh := liminf_ge A n
  rwa [H] at hh

lemma x_Ioo {ε : ℝ} {k : ℕ} (hε : ε > 0) (h : A.α k ∈ Ioc (x-ε) x) :
    ∃n ≥ k, A.x n ∈ Ioo (x-ε) (x+ε) := by
  have hα : sInf {y | ∃n ≥ k, A.x n = y} ≤ x := h.2
  obtain ⟨v, ⟨n, hn, hv⟩, hvlt⟩ :=
    (Real.sInf_le_iff (A_BddBelow k) (A_nonempty k)).mp hα ε hε
  refine ⟨n, hn, ?_, ?_⟩
  · exact h.1.trans_le (csInf_le (A_BddBelow k) (sub_self A.x k n hn))
  · rwa [hv]

lemma nat_converge_zero : Tendsto (fun k : ℕ => 1/(k.succ : ℝ)) atTop (𝓝 0) := by
  simpa only [Nat.cast_succ] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma α_left_converge : Tendsto (fun k : ℕ => x-1/k.succ) atTop (𝓝 x) := by
  simpa only [sub_zero] using nat_converge_zero.const_sub x

lemma α_right_converge : Tendsto (fun k : ℕ => x+1/k.succ) atTop (𝓝 x) := by
  simpa only [add_zero] using nat_converge_zero.const_add x

lemma α_subseq_converge {φ : ℕ → ℝ}
    (h : ∀k : ℕ, φ k.succ ∈ Ioo (x-1/k.succ) (x+1/k.succ)) :
    Tendsto φ atTop (𝓝 x) := by
  have ht : Tendsto (fun k : ℕ => φ k.succ) atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le α_left_converge α_right_converge
      (fun k => (h k).1.le) (fun k => (h k).2.le)
  exact (tendsto_add_atTop_iff_nat 1).mp ht

private lemma source_cluster_liminf (A : real_liminf) :
    MapClusterPt (lim_inf A) atTop A.x := by
  have hc : atTop.IsCoboundedUnder (· ≥ ·) A.x := by
    refine ⟨lim_inf A, ?_⟩
    intro b hb
    have hh : ∀ᶠn : ℕ in atTop, b ≤ A.x n := hb
    obtain ⟨k, hk⟩ := eventually_atTop.mp hh
    have hl : b ≤ A.α k := by
      apply le_csInf (A_nonempty k)
      rintro y ⟨n, hn, rfl⟩
      exact hk n hn
    exact hl.trans (liminf_ge A k)
  have hh := MapClusterPt.liminf hc A.hx.isBoundedUnder_of_range
  rwa [←lim_inf_eq_filter_liminf A] at hh

lemma Aφ_n (H : lim_inf A = x) (n : ℕ) (Aφn : ℕ) :
    ∃m ≥ 1+Aφn, A.x m ∈ Ioo (x-1/n.succ) (x+1/n.succ) := by
  have hc := source_cluster_liminf A
  rw [H] at hc
  have hf := hc.frequently (Ioo_mem_nhds (sub_lt_self x (succ_ge_zero n))
    (lt_add_of_pos_right x (succ_ge_zero n)))
  exact frequently_atTop.mp hf (1+Aφn)

@[simp]
noncomputable def Aφ (H : lim_inf A = x) : ℕ → ℕ
  | 0 => 0
  | n+1 => (Aφ_n (A := A) (x := x) H n (Aφ H n)).choose

variable (H : lim_inf A = x)
local notation "A_φ" => Aφ (A := A) (x := x) H

lemma Aφ_sub : ∀k : ℕ, (A.x ∘ A_φ) k.succ ∈ Ioo (x-1/k.succ) (x+1/k.succ) := by
  intro k
  exact (Aφ_n (A := A) (x := x) H k (A_φ k)).choose_spec.2

lemma Aφ_mono : StrictMono A_φ := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hh := (Aφ_n (A := A) (x := x) H k (A_φ k)).choose_spec.1
  change 1+A_φ k ≤ A_φ (k+1) at hh
  omega

lemma seq_tendsto_of_liminf (H : lim_inf A = x) :
    ∃φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (A.x ∘ φ) atTop (𝓝 x) := by
  have hc := source_cluster_liminf A
  rw [H] at hc
  exact Filter.subseq_tendsto_of_neBot hc
end
end OptlibRecovery.ImageLiminf
