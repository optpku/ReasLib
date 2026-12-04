/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ReasLib.MeasureTheory.Function.L2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Finiteness

/-!
# Uniform integrability and convergence of integrals

On a finite measure space, the de la Vallée Poussin criterion characterizes uniform
integrability of an integrable real family by a uniform integral bound for a
nondecreasing, convex, superlinear function of its absolute values. A uniform Lᵖ
bound with p > 1 also gives uniform integrability in L¹.

The module proves stability under operations including sums, domination and restriction.
It also gives convergence of integrals for uniformly integrable sequences converging
almost everywhere on a finite measure space, with a version for set integrals over
sets of finite measure.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

universe u v

/-- Superlinear growth yields an eventual linear lower bound. -/
private lemma eventually_mul_le_of_superlinear {H : ℝ≥0 → ℝ≥0}
    (hH : Tendsto (fun x : ℝ≥0 ↦ (H x : ℝ) / (x : ℝ)) atTop atTop) (R : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ ⦃x : ℝ≥0⦄, A ≤ x → R * x ≤ H x := by
  have hR : ∀ᶠ x : ℝ≥0 in atTop, (R : ℝ) ≤ (H x : ℝ) / (x : ℝ) :=
    tendsto_atTop.mp hH (R : ℝ)
  rcases Filter.mem_atTop_sets.mp hR with ⟨A0, hA0⟩
  refine ⟨max A0 1, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ≥0) ≤ x := le_trans (le_max_right A0 1) hx
  have hx0 : (0 : ℝ) < x := by
    exact lt_of_lt_of_le zero_lt_one (show (1 : ℝ) ≤ x by exact_mod_cast hx1)
  have hratio : (R : ℝ) ≤ (H x : ℝ) / (x : ℝ) := hA0 x (le_trans (le_max_left A0 1) hx)
  have hmul_real : (R : ℝ) * x ≤ H x := by
    exact (le_div_iff₀ hx0).mp hratio
  exact_mod_cast hmul_real

/-- Truncated excess is bounded by the corresponding tail indicator. -/
private lemma nnreal_sub_le_indicator_self (a y : ℝ≥0) :
    y - a ≤ ({t : ℝ≥0 | a ≤ t}.indicator id y) := by
  by_cases hay : a ≤ y
  · simp [Set.indicator, hay]
  · simp [Set.indicator, hay, tsub_eq_zero_of_le (le_of_not_ge hay)]

/-- On `[0, ∞)`, `ℝ≥0` subtraction matches the real bump `max (x - a) 0`. -/
private lemma nnreal_sub_eq_max {x : ℝ} (hx : 0 ≤ x) (a : ℝ≥0) :
    (((x.toNNReal - a : ℝ≥0) : ℝ)) = max (x - a) 0 := by
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ hx]

/-- When the cutoff sequence dominates the identity on `ℕ`, the
de la Vallée Poussin series is actually a finite sum at every point. -/
private lemma de_la_Vallee_Poussin_series_eq_sum {a : ℕ → ℝ≥0}
    (ha_lower : ∀ n : ℕ, (n : ℝ≥0) ≤ a n) (x : ℝ≥0) {N : ℕ} (hN : x < N) :
    (∑' n : ℕ, (x - a n)) = ∑ n ∈ Finset.range N, (x - a n) := by
  refine tsum_eq_sum (fun n hn ↦ ?_)
  have hn' : N ≤ n := Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)
  have hxlt : x < (n : ℝ≥0) := lt_of_lt_of_le hN (by exact_mod_cast hn')
  exact tsub_eq_zero_of_le (hxlt.le.trans (ha_lower n))

/-- Each bump function `x ↦ max (x - c) 0` is convex on `[0, ∞)`. -/
private lemma de_la_Vallee_Poussin_bump_convex (c : ℝ≥0) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ max (x - c) 0) := by
  simpa only [Pi.sup_def, Pi.add_def, id_eq, sub_eq_add_neg] using
    (((convexOn_id (convex_Ici (0 : ℝ))).add_const (-(c : ℝ))).sup
      (convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))))

/-- Finite sums of the bump functions remain convex on `[0, ∞)`. -/
private lemma de_la_Vallee_Poussin_partial_sum_convex (a : ℕ → ℝ≥0) :
    ∀ N : ℕ,
      ConvexOn ℝ (Ici (0 : ℝ))
        (fun x : ℝ ↦ ∑ n ∈ Finset.range N, max (x - a n) 0) := by
  intro N
  induction N with
  | zero =>
      simpa using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  | succ N ih =>
      simpa only [Finset.sum_range_succ, Pi.add_def] using
        ih.add (de_la_Vallee_Poussin_bump_convex (a N))

/-- Uniform integrability lets one choose an increasing cutoff
sequence with geometric control of the truncated excess integrals. -/
private lemma exists_monotone_cutoff_sequence
    {α : Type u} {ι : Type v} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ι → α → ℝ} (hUI : UniformIntegrable f 1 μ) :
    ∃ a : ℕ → ℝ≥0,
      Monotone a ∧
      (∀ n : ℕ, (n : ℝ≥0) ≤ a n) ∧
      ∀ n i,
        ∫⁻ x, ((‖f i x‖₊ - a n : ℝ≥0) : ℝ≥0∞) ∂μ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  have hspec :
      ∀ n : ℕ, ∃ C : ℝ≥0, ∀ i,
        eLpNorm ({x | C ≤ ‖f i x‖₊}.indicator (f i)) 1 μ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦
    hUI.spec one_ne_zero ENNReal.one_ne_top (show 0 < (1 / 2 : ℝ) ^ (n + 1) by positivity)
  let c : ℕ → ℝ≥0 := fun n ↦
    Classical.choose (hspec n)
  let a : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0) + (Finset.range (n + 1)).sup c
  refine ⟨a, ?_, ?_, ?_⟩
  · -- The finite supremum term and the linear term are both increasing.
    intro m n hmn
    refine add_le_add (by exact_mod_cast hmn) ?_
    exact Finset.sup_mono fun k hk ↦
      Finset.mem_range.mpr <| lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn)
  · intro n
    exact le_add_of_nonneg_right bot_le
  · intro n i
    have hc :
        eLpNorm ({x | c n ≤ ‖f i x‖₊}.indicator (f i)) 1 μ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) :=
      (Classical.choose_spec (hspec n)) i
    have hca : c n ≤ a n := by
      refine le_trans ?_ (le_add_of_nonneg_left bot_le)
      exact Finset.le_sup (by simp)
    have hpoint :
        ∀ x, (‖f i x‖₊ - a n : ℝ≥0) ≤
          ({y : α | c n ≤ ‖f i y‖₊}.indicator (fun y ↦ ‖f i y‖₊) x) := by
      intro x
      exact (tsub_le_tsub_left hca _).trans <| nnreal_sub_le_indicator_self (c n) ‖f i x‖₊
    calc
      ∫⁻ x, ((‖f i x‖₊ - a n : ℝ≥0) : ℝ≥0∞) ∂μ ≤
          ∫⁻ x, (({y : α | c n ≤ ‖f i y‖₊}.indicator (fun y ↦ ‖f i y‖₊) x : ℝ≥0) : ℝ≥0∞) ∂μ := by
            refine lintegral_mono fun x ↦ ?_
            exact ENNReal.coe_le_coe.2 (hpoint x)
      _ = eLpNorm ({x | c n ≤ ‖f i x‖₊}.indicator (f i)) 1 μ := by
            rw [eLpNorm_one_eq_lintegral_enorm]
            simp_rw [enorm_eq_nnnorm, nnnorm_indicator_eq_indicator_nnnorm]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := hc

/-- The de la Vallée Poussin series is monotone and convex. -/
private lemma de_la_Vallee_Poussin_series_mono_convex {a : ℕ → ℝ≥0}
    (ha_lower : ∀ n : ℕ, (n : ℝ≥0) ≤ a n) :
    Monotone (fun x : ℝ≥0 ↦ ∑' n : ℕ, (x - a n)) ∧
      ConvexOn ℝ (Ici (0 : ℝ))
        (fun x ↦ ((∑' n : ℕ, (x.toNNReal - a n) : ℝ≥0) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · -- Compare the common finite truncation at a level beyond `y`.
    intro x y hxy
    let N : ℕ := Nat.floor y + 1
    have hyN : y < N := by
      simpa [N] using Nat.lt_floor_add_one y
    have hxN : x < N := lt_of_le_of_lt hxy hyN
    have hxsum := de_la_Vallee_Poussin_series_eq_sum ha_lower x hxN
    have hysum := de_la_Vallee_Poussin_series_eq_sum ha_lower y hyN
    simpa [hxsum, hysum] using
      (Finset.sum_le_sum fun n hn ↦ tsub_le_tsub_right hxy _)
  · refine ⟨convex_Ici (0 : ℝ), ?_⟩
    intro x hx y hy a₁ b₁ ha₁ hb₁ hab
    let N : ℕ := Nat.floor (max x y) + 1
    have hmaxN : max x y < N := by
      simpa [N] using Nat.lt_floor_add_one (max x y)
    have hxN : x.toNNReal < N := by
      exact (Real.toNNReal_lt_iff_lt_coe hx).2 (by exact_mod_cast (lt_of_le_of_lt (le_max_left x y) hmaxN))
    have hyN : y.toNNReal < N := by
      exact (Real.toNNReal_lt_iff_lt_coe hy).2 (by exact_mod_cast (lt_of_le_of_lt (le_max_right x y) hmaxN))
    have hcombo_nonneg : 0 ≤ a₁ * x + b₁ * y := add_nonneg (mul_nonneg ha₁ hx) (mul_nonneg hb₁ hy)
    have hcombo_le : a₁ * x + b₁ * y ≤ max x y := by
      simpa only [smul_eq_mul] using Convex.combo_le_max x y ha₁ hb₁ hab
    have hcomboN : (a₁ * x + b₁ * y).toNNReal < N := by
      exact (Real.toNNReal_lt_iff_lt_coe hcombo_nonneg).2
        (by exact_mod_cast (lt_of_le_of_lt hcombo_le hmaxN))
    have hxsum :
        ((∑' n : ℕ, (x.toNNReal - a n) : ℝ≥0) : ℝ) =
          ∑ n ∈ Finset.range N, max (x - a n) 0 := by
      simpa [nnreal_sub_eq_max hx] using
        congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) (de_la_Vallee_Poussin_series_eq_sum ha_lower x.toNNReal hxN)
    have hysum :
        ((∑' n : ℕ, (y.toNNReal - a n) : ℝ≥0) : ℝ) =
          ∑ n ∈ Finset.range N, max (y - a n) 0 := by
      simpa [nnreal_sub_eq_max hy] using
        congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) (de_la_Vallee_Poussin_series_eq_sum ha_lower y.toNNReal hyN)
    have hcombosum :
        ((∑' n : ℕ, (((a₁ * x + b₁ * y).toNNReal) - a n) : ℝ≥0) : ℝ) =
          ∑ n ∈ Finset.range N, max (a₁ * x + b₁ * y - a n) 0 := by
      simpa [nnreal_sub_eq_max hcombo_nonneg] using
        congrArg (fun t : ℝ≥0 ↦ (t : ℝ))
          (de_la_Vallee_Poussin_series_eq_sum ha_lower (a₁ * x + b₁ * y).toNNReal hcomboN)
    -- Reduce the infinite series to one common finite convex partial sum.
    simpa [smul_eq_mul, hxsum, hysum, hcombosum] using
      (de_la_Vallee_Poussin_partial_sum_convex a N).2 hx hy ha₁ hb₁ hab

/-- The de la Vallée Poussin series has superlinear growth. -/
private lemma de_la_Vallee_Poussin_series_superlinear {a : ℕ → ℝ≥0}
    (ha_mono : Monotone a) (ha_lower : ∀ n : ℕ, (n : ℝ≥0) ≤ a n) :
    Tendsto (fun x : ℝ≥0 ↦ ((∑' n : ℕ, (x - a n) : ℝ≥0) : ℝ) / (x : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro R
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * R)
  let A : ℝ≥0 := max 1 (2 * a n)
  filter_upwards [Filter.eventually_ge_atTop A] with x hx
  have hx1 : (1 : ℝ≥0) ≤ x := le_trans (le_max_left 1 (2 * a n)) hx
  have hx0 : (0 : ℝ) < x := by
    exact lt_of_lt_of_le zero_lt_one (show (1 : ℝ) ≤ x by exact_mod_cast hx1)
  have hx2 : 2 * a n ≤ x := le_trans (le_max_right 1 (2 * a n)) hx
  let N : ℕ := Nat.floor x + 1
  have hxN : x < N := by
    simpa [N] using Nat.lt_floor_add_one x
  have hNle : n + 1 ≤ N := by
    have hxn : (n : ℝ≥0) ≤ x := by
      exact le_trans (ha_lower n) <| by
        have : a n ≤ x := by
          have hx2' : a n + a n ≤ x := by simpa [two_mul] using hx2
          exact le_trans (le_add_of_nonneg_left bot_le) hx2'
        exact this
    have hxn' : n < N := by
      exact_mod_cast (lt_of_le_of_lt hxn hxN : (n : ℝ≥0) < N)
    exact Nat.succ_le_of_lt hxn'
  have hsum_eq := de_la_Vallee_Poussin_series_eq_sum ha_lower x hxN
  have hterm :
      ∀ k ∈ Finset.range (n + 1), (x / 2 : ℝ≥0) ≤ x - a k := by
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hak : a k ≤ a n := ha_mono hk'
    have hanx : a n ≤ x := by
      have hx2' : a n + a n ≤ x := by simpa [two_mul] using hx2
      exact le_trans (le_add_of_nonneg_left bot_le) hx2'
    have hakx : a k ≤ x := le_trans hak hanx
    have hxk_real : (x : ℝ) / 2 ≤ x - a k := by
      have hx2_real : (2 : ℝ) * a n ≤ x := by exact_mod_cast hx2
      have hak_real : (a k : ℝ) ≤ a n := by exact_mod_cast hak
      nlinarith
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sub hakx]
    simpa using hxk_real
  have hpartial :
      ((n + 1 : ℝ≥0) * (x / 2)) ≤
        ∑ k ∈ Finset.range N, (x - a k) := by
    calc
      ((n + 1 : ℝ≥0) * (x / 2)) = ∑ k ∈ Finset.range (n + 1), (x / 2 : ℝ≥0) := by
        simp
      _ ≤ ∑ k ∈ Finset.range (n + 1), (x - a k) := by
        exact Finset.sum_le_sum fun k hk ↦ hterm k hk
      _ ≤ ∑ k ∈ Finset.range N, (x - a k) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset.mpr fun k hk ↦ Finset.mem_range.mpr (lt_of_lt_of_le hk hNle))
          (fun k hk hkn ↦ bot_le)
  have hratio :
      ((n + 1 : ℝ) / 2) ≤ ((∑' m : ℕ, (x - a m) : ℝ≥0) : ℝ) / (x : ℝ) := by
    have hsum_real :
        ((∑' m : ℕ, (x - a m) : ℝ≥0) : ℝ) =
          ∑ k ∈ Finset.range N, ((x - a k : ℝ≥0) : ℝ) := by
      simpa using congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) hsum_eq
    have hpartial' : ((n + 1 : ℝ) * (x / 2)) ≤ ((∑' m : ℕ, (x - a m) : ℝ≥0) : ℝ) := by
      have hpartial_real : (((n + 1 : ℝ≥0) * (x / 2) : ℝ≥0) : ℝ) ≤
          ((∑ k ∈ Finset.range N, (x - a k) : ℝ≥0) : ℝ) := by
        exact_mod_cast hpartial
      simpa [hsum_real] using hpartial_real
    have hmul : (((n + 1 : ℝ) / 2) * x) ≤ ((∑' m : ℕ, (x - a m) : ℝ≥0) : ℝ) := by
      nlinarith
    exact (le_div_iff₀ hx0).mpr hmul
  exact le_trans (by nlinarith) hratio

/-- The de la Vallée Poussin series has uniformly bounded integrals under
the geometric tail estimates for the cutoff sequence. -/
private lemma de_la_Vallee_Poussin_series_lintegral_bound
    {α : Type u} {ι : Type v} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) {a : ℕ → ℝ≥0}
    (ha_lower : ∀ n : ℕ, (n : ℝ≥0) ≤ a n)
    (ha_tail : ∀ n i,
      ∫⁻ x, ((‖f i x‖₊ - a n : ℝ≥0) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) :
    ∃ C : ℝ≥0, ∀ i,
      ∫⁻ x, ((∑' n : ℕ, (‖f i x‖₊ - a n) : ℝ≥0) : ℝ≥0∞) ∂μ ≤ C := by
  refine ⟨1, ?_⟩
  intro i
  -- Apply monotone convergence termwise to the nonnegative series defining `H`.
  have hseries :
      (fun x ↦ ((∑' n : ℕ, (‖f i x‖₊ - a n) : ℝ≥0) : ℝ≥0∞)) =
        fun x ↦ ∑' n : ℕ, ((‖f i x‖₊ - a n : ℝ≥0) : ℝ≥0∞) := by
    funext x
    let N : ℕ := Nat.floor ‖f i x‖₊ + 1
    have hxN : ‖f i x‖₊ < N := by
      simpa [N] using Nat.lt_floor_add_one ‖f i x‖₊
    have hsumNN := de_la_Vallee_Poussin_series_eq_sum ha_lower ‖f i x‖₊ hxN
    have hsumEN :
        (∑' n : ℕ, ((‖f i x‖₊ - a n : ℝ≥0) : ℝ≥0∞)) =
          ∑ n ∈ Finset.range N, ((‖f i x‖₊ - a n : ℝ≥0) : ℝ≥0∞) := by
      refine tsum_eq_sum (fun n hn ↦ ?_)
      have hn' : N ≤ n := Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)
      have hxlt : ‖f i x‖₊ < (n : ℝ≥0) := lt_of_lt_of_le hxN (by exact_mod_cast hn')
      simp [tsub_eq_zero_of_le (hxlt.le.trans (ha_lower n))]
    rw [hsumEN]
    simpa using congrArg (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) hsumNN
  calc
    ∫⁻ x, ((∑' n : ℕ, (‖f i x‖₊ - a n) : ℝ≥0) : ℝ≥0∞) ∂μ =
        ∑' n : ℕ, ∫⁻ x, ((‖f i x‖₊ - a n : ℝ≥0) : ℝ≥0∞) ∂μ := by
          rw [hseries]
          rw [lintegral_tsum fun n ↦
            (((hf i).aestronglyMeasurable.nnnorm.aemeasurable).sub_const (a n)).coe_nnreal_ennreal]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
          exact ENNReal.tsum_le_tsum (ha_tail · i)
    _ = 1 := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_tsum_of_nonneg]
          · have hsum : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) := summable_geometric_two
            have hshift : (∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1))) = 1 := by
              have hzeroadd := hsum.tsum_eq_zero_add
              rw [tsum_geometric_two, show ((1 / 2 : ℝ) ^ 0) = 1 by norm_num] at hzeroadd
              linarith
            simpa using hshift
          · intro n
            positivity
          · exact (summable_nat_add_iff 1).2 summable_geometric_two

/-- The de la Vallée Poussin criterion. An integrable family of real-valued functions on a
finite measure space is uniformly integrable at exponent one if and only if there exists a
nondecreasing, convex, superlinear function on the nonnegative half-line whose values at the
norms of the family have uniformly bounded lower integrals. -/
theorem uniformIntegrable_iff_exists_superlinear_convex
    {α : Type u} {ι : Type v} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    UniformIntegrable f 1 μ ↔
      ∃ H : ℝ≥0 → ℝ≥0,
        Monotone H ∧
        ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ (H x.toNNReal : ℝ)) ∧
        Tendsto (fun x : ℝ≥0 ↦ (H x : ℝ) / (x : ℝ)) atTop atTop ∧
        ∃ C : ℝ≥0, ∀ i, ∫⁻ x, (H ‖f i x‖₊ : ℝ≥0∞) ∂μ ≤ C := by
  constructor
  · intro hUI
    rcases exists_monotone_cutoff_sequence hUI with ⟨a, ha_mono, ha_lower, ha_tail⟩
    let H : ℝ≥0 → ℝ≥0 := fun x ↦ ∑' n : ℕ, (x - a n)
    obtain ⟨hH_mono, hH_convex⟩ := de_la_Vallee_Poussin_series_mono_convex ha_lower
    have hH_growth :
        Tendsto (fun x : ℝ≥0 ↦ (H x : ℝ) / (x : ℝ)) atTop atTop :=
      de_la_Vallee_Poussin_series_superlinear ha_mono ha_lower
    rcases de_la_Vallee_Poussin_series_lintegral_bound hf ha_lower ha_tail with ⟨C, hC⟩
    refine ⟨H, hH_mono, hH_convex, hH_growth, C, fun i ↦ ?_⟩
    simpa [H] using hC i
  · intro hH
    rcases hH with ⟨H, _, _, hH_growth, C, hC⟩
    refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun i ↦ (hf i).aestronglyMeasurable) ?_
    intro ε hε
    let εnn : ℝ≥0 := ⟨ε, hε.le⟩
    let q : ℝ≥0 := εnn / (C + 1)
    have hq : 0 < q := div_pos hε (by positivity)
    obtain ⟨A, hA⟩ := eventually_mul_le_of_superlinear hH_growth q⁻¹
    refine ⟨A, fun i ↦ ?_⟩
    let s : Set α := {x | A ≤ ‖f i x‖₊}
    -- Use the superlinear lower bound to dominate the tail by the `H`-integral.
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc
      ∫⁻ x, ‖s.indicator (f i) x‖ₑ ∂μ ≤
          ∫⁻ x, (q : ℝ≥0∞) * (H ‖f i x‖₊ : ℝ≥0∞) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
          have hdom : q⁻¹ * ‖f i x‖₊ ≤ H ‖f i x‖₊ := hA hx
          have hscaled := mul_le_mul_of_nonneg_left hdom (zero_le : 0 ≤ q)
          simpa only [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] using hscaled
        · simp [Set.indicator_of_notMem hx]
      _ = (q : ℝ≥0∞) * ∫⁻ x, (H ‖f i x‖₊ : ℝ≥0∞) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ (q : ℝ≥0∞) * C := mul_le_mul_right (hC i) _
      _ ≤ ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_eq_coe_nnreal hε.le, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        change q * C ≤ εnn
        calc
          q * C ≤ q * (C + 1) := mul_le_mul_right (le_add_of_nonneg_right zero_le_one) _
          _ = εnn := div_mul_cancel₀ _ (by positivity)

section BoundedLp

universe w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type w} [NormedAddCommGroup E]

/-- On a finite measure space, a family of functions in a normed additive commutative group
with uniformly bounded `L^p` seminorms is uniformly integrable at exponent one when `p > 1`. -/
theorem uniformIntegrable_of_bounded_memLp_family_of_one_lt (μ : Measure Ω)
    [IsFiniteMeasure μ]
    {ι : Type v} {p : ℝ} (hp : 1 < p) {f : ι → Ω → E}
    (hf_memLp : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (hf_bdd : ∃ C : NNReal, ∀ i, eLpNorm (f i) (ENNReal.ofReal p) μ ≤ C) :
    UniformIntegrable f 1 μ := by
  rcases hf_bdd with ⟨C, hC⟩
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have h1_le_q : (1 : ℝ≥0∞) ≤ q := by
    exact ENNReal.one_le_ofReal.mpr hp.le
  let B : NNReal := max C 1
  have hB : ∀ i, eLpNorm (f i) q μ ≤ (B : ℝ≥0∞) := by
    intro i
    exact le_trans (hC i) (by exact_mod_cast le_max_left C (1 : NNReal))
  have hBpos : 0 < (B : ℝ) := by
    exact NNReal.coe_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  let r : ℝ := 1 - 1 / p
  have hr_pos : 0 < r := by
    dsimp [r]
    have hp_inv_lt : 1 / p < 1 / 1 := one_div_lt_one_div_of_lt zero_lt_one hp
    linarith
  have hbound1 : ∀ i, eLpNorm (f i) 1 μ ≤ (B : ℝ≥0∞) * μ Set.univ ^ r := by
    intro i
    -- Proof comment: compare the `L¹` and `L^p` seminorms on the whole finite measure space.
    calc
      eLpNorm (f i) 1 μ ≤ eLpNorm (f i) q μ * μ Set.univ ^ r := by
        simpa [q, r, hp0.ne', ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, one_div] using
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1_le_q
            ((hf_memLp i).aestronglyMeasurable))
      _ ≤ (B : ℝ≥0∞) * μ Set.univ ^ r := by
        gcongr
        exact hB i
  refine ⟨fun i ↦ (hf_memLp i).aestronglyMeasurable, ?_, ?_⟩
  · intro ε hε
    let δ : ℝ := (ε / B) ^ (1 / r)
    have hδpos : 0 < δ := by
      -- Proof comment: `δ` is positive because both `ε` and the uniform bound `B` are positive.
      dsimp [δ]
      exact Real.rpow_pos_of_pos (div_pos hε hBpos) _
    refine ⟨δ, hδpos, ?_⟩
    intro i s hs hμs
    have hmeas_restrict : AEStronglyMeasurable (f i) (μ.restrict s) :=
      ((hf_memLp i).aestronglyMeasurable).mono_measure Measure.restrict_le_self
    have hcomp :
        eLpNorm (s.indicator (f i)) 1 μ ≤
          eLpNorm (f i) q (μ.restrict s) * μ s ^ r := by
      -- Proof comment: move to the restricted measure on `s` and compare exponents there.
      simpa [q, eLpNorm_indicator_eq_eLpNorm_restrict hs, r, hp0.ne', ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le, one_div, Measure.restrict_apply' hs, Set.univ_inter] using
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1_le_q hmeas_restrict)
    have hrestrict : eLpNorm (f i) q (μ.restrict s) ≤ (B : ℝ≥0∞) := by
      exact le_trans
        (eLpNorm_mono_measure (f i) Measure.restrict_le_self)
        (hB i)
    have hδr_real : δ ^ r = ε / B := by
      simpa [δ] using Real.rpow_inv_rpow (div_nonneg hε.le hBpos.le) hr_pos.ne'
    have hδr : ENNReal.ofReal δ ^ r = ENNReal.ofReal (ε / B) := by
      simpa [ENNReal.ofReal_rpow_of_nonneg hδpos.le hr_pos.le] using
        congrArg ENNReal.ofReal hδr_real
    have hμsr : μ s ^ r ≤ ENNReal.ofReal ε / (B : ℝ≥0∞) := by
      -- Proof comment: the choice of `δ` makes the measure factor `μ s ^ r` small enough.
      calc
        μ s ^ r ≤ ENNReal.ofReal δ ^ r := ENNReal.rpow_le_rpow hμs hr_pos.le
        _ = ENNReal.ofReal (ε / B) := hδr
        _ = ENNReal.ofReal ε / (B : ℝ≥0∞) := by
          simpa using (ENNReal.ofReal_div_of_pos hBpos)
    calc
      eLpNorm (s.indicator (f i)) 1 μ
          ≤ eLpNorm (f i) q (μ.restrict s) * μ s ^ r := hcomp
      _ ≤ (B : ℝ≥0∞) * μ s ^ r := by
        gcongr
      _ ≤ (B : ℝ≥0∞) * (ENNReal.ofReal ε / (B : ℝ≥0∞)) := by
        gcongr
      _ = ENNReal.ofReal ε := by
        rw [mul_comm, ENNReal.div_mul_cancel (by exact_mod_cast hBpos.ne') ENNReal.coe_ne_top]
  · refine ⟨(((B : ℝ≥0∞) * μ Set.univ ^ r).toNNReal), ?_⟩
    intro i
    -- Proof comment: the same exponent comparison gives a uniform `L¹` bound on the whole
    -- family, which is the boundedness component of `UniformIntegrable`.
    rw [ENNReal.coe_toNNReal]
    · exact hbound1 i
    · exact (ENNReal.mul_lt_top ENNReal.coe_lt_top (by finiteness)).ne

/-- On a finite measure space, a bornologically bounded subset of `Lp E (ENNReal.ofReal p) μ`
is uniformly integrable at exponent one when the real exponent satisfies `p > 1`, for any normed
additive commutative group `E`. -/
theorem uniformIntegrable_of_bounded_memLp_of_one_lt (μ : Measure Ω) [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 < p) {F : Set (Lp E (ENNReal.ofReal p) μ)}
    (hF_bdd : by
      -- Local instance justification (proof-local temporary data): canonical Lp bornology needs this hp-derived Fact, which cannot be inferred from hp automatically.
      letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
      exact Bornology.IsBounded F) :
    UniformIntegrable ((↑) : F → Ω → E) 1 μ := by
  -- Local instance justification (proof-local temporary data): canonical Lp norm and bornology need the same hp-derived Fact, without an additional assumption.
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨C, hCpos, hC⟩ := hF_bdd.exists_pos_norm_le
  let B : NNReal := ⟨C, le_of_lt hCpos⟩
  refine uniformIntegrable_of_bounded_memLp_family_of_one_lt μ hp
    (fun f ↦ Lp.memLp (f : Lp E (ENNReal.ofReal p) μ)) ?_
  refine ⟨B, fun f ↦ ?_⟩
  have hnorm : ‖(f : Lp E (ENNReal.ofReal p) μ)‖ ≤ C := hC f f.2
  have hnnorm : ‖(f : Lp E (ENNReal.ofReal p) μ)‖₊ ≤ B := by
    exact_mod_cast hnorm
  have henorm : ‖(f : Lp E (ENNReal.ofReal p) μ)‖ₑ ≤ B := by
    simpa [enorm_eq_nnnorm] using hnnorm
  simpa [Lp.enorm_def] using henorm

end BoundedLp

section FamilyOperations

namespace UniformIntegrable

variable {α β γ ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup β] {p : ℝ≥0∞} {f g : ι → α → β}

/-- Reindexing a uniformly integrable family along any map preserves uniform integrability at
the same exponent. -/
theorem comp (hf : UniformIntegrable f p μ) (k : κ → ι) :
    UniformIntegrable (f ∘ k) p μ := by
  obtain ⟨hfm, hsmall, C, hC⟩ := hf
  refine ⟨fun j ↦ hfm (k j), ?_, C, fun j ↦ hC (k j)⟩
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hsmall hε
  exact ⟨δ, hδ, fun j s hs hμs ↦ hbound (k j) s hs hμs⟩

/-- If a family is uniformly integrable at a positive real exponent, the pointwise powers of
its norms at that exponent form a uniformly integrable family at exponent `1`. -/
theorem norm_rpow {r : ℝ} (hf : UniformIntegrable f (ENNReal.ofReal r) μ) (hr : 0 < r) :
    UniformIntegrable (fun i x ↦ ‖f i x‖ ^ r) 1 μ := by
  have hcont : Continuous (fun x : β ↦ ‖x‖ ^ r) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hr.le
  have hnorm (g : α → β) :
      eLpNorm (fun x ↦ ‖g x‖ ^ r) 1 μ = eLpNorm g (ENNReal.ofReal r) μ ^ r := by
    simpa only [one_mul] using eLpNorm_norm_rpow (p := 1) (μ := μ) g hr
  obtain ⟨C, hC⟩ := hf.2.2
  refine ⟨fun i ↦ hcont.comp_aestronglyMeasurable (hf.aestronglyMeasurable i),
    ?_, C ^ r, fun i ↦ ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hf.unifIntegrable (Real.rpow_pos_of_pos hε r⁻¹)
    refine ⟨δ, hδ, fun i s hs hμs ↦ ?_⟩
    have hindicator :
        s.indicator (fun x ↦ ‖f i x‖ ^ r) = fun x ↦ ‖s.indicator (f i) x‖ ^ r := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx, Real.zero_rpow hr.ne']
    rw [hindicator, hnorm]
    calc
      _ ≤ (ENNReal.ofReal (ε ^ r⁻¹)) ^ r :=
        ENNReal.rpow_le_rpow (hbound i s hs hμs) hr.le
      _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hr.le,
          ← Real.rpow_mul hε.le, inv_mul_cancel₀ hr.ne', Real.rpow_one]
  · rw [hnorm, ENNReal.coe_rpow_of_nonneg C hr.le]
    exact ENNReal.rpow_le_rpow (hC i) hr.le

/-- An almost everywhere strongly measurable family is uniformly integrable at a positive
exponent `r` if the pointwise `r`-th powers of its norms are uniformly integrable at exponent
one. The small-set and global seminorm bounds transfer by taking the `r`-th root. -/
theorem of_norm_rpow {r : ℝ} (hf : UniformIntegrable (fun i x ↦ ‖f i x‖ ^ r) 1 μ)
    (hr : 0 < r) (hfm : ∀ i, AEStronglyMeasurable (f i) μ) :
    UniformIntegrable f (ENNReal.ofReal r) μ := by
  have hr_inv : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  have hnorm (g : α → β) :
      (eLpNorm (fun x ↦ ‖g x‖ ^ r) 1 μ) ^ r⁻¹ = eLpNorm g (ENNReal.ofReal r) μ := by
    rw [show eLpNorm (fun x ↦ ‖g x‖ ^ r) 1 μ = eLpNorm g (ENNReal.ofReal r) μ ^ r by
      simpa only [one_mul] using eLpNorm_norm_rpow (p := 1) (μ := μ) g hr]
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
  obtain ⟨C, hC⟩ := hf.2.2
  refine ⟨hfm, ?_, C ^ r⁻¹, fun i ↦ ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hf.unifIntegrable (Real.rpow_pos_of_pos hε r)
    refine ⟨δ, hδ, fun i s hs hμs ↦ ?_⟩
    have hindicator :
        s.indicator (fun x ↦ ‖f i x‖ ^ r) = fun x ↦ ‖s.indicator (f i) x‖ ^ r := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx, Real.zero_rpow hr.ne']
    calc
      eLpNorm (s.indicator (f i)) (ENNReal.ofReal r) μ =
          eLpNorm (s.indicator (fun x ↦ ‖f i x‖ ^ r)) 1 μ ^ r⁻¹ := by
        rw [hindicator, hnorm]
      _ ≤ (ENNReal.ofReal (ε ^ r)) ^ r⁻¹ :=
        ENNReal.rpow_le_rpow (hbound i s hs hμs) hr_inv
      _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hr_inv,
          ← Real.rpow_mul hε.le, mul_inv_cancel₀ hr.ne', Real.rpow_one]
  · rw [← hnorm (f i), ENNReal.coe_rpow_of_nonneg C hr_inv]
    exact ENNReal.rpow_le_rpow (hC i) hr_inv

/-- The pointwise sum of two uniformly integrable families with the same index is uniformly
integrable for `1 ≤ p`. Minkowski's inequality combines their small-set and global bounds. -/
theorem add (hf : UniformIntegrable f p μ) (hg : UniformIntegrable g p μ) (hp : 1 ≤ p) :
    UniformIntegrable (f + g) p μ := by
  obtain ⟨Cf, hCf⟩ := hf.2.2
  obtain ⟨Cg, hCg⟩ := hg.2.2
  refine ⟨fun i ↦ (hf.aestronglyMeasurable i).add (hg.aestronglyMeasurable i),
    hf.unifIntegrable.add hg.unifIntegrable hp hf.aestronglyMeasurable hg.aestronglyMeasurable,
    Cf + Cg, fun i ↦ ?_⟩
  rw [ENNReal.coe_add]
  exact (eLpNorm_add_le (hf.aestronglyMeasurable i) (hg.aestronglyMeasurable i) hp).trans
    (add_le_add (hCf i) (hCg i))

/-- The pointwise difference of two uniformly integrable families with the same index is
uniformly integrable for `1 ≤ p`. Negating the second family leaves its seminorm bounds unchanged. -/
theorem sub (hf : UniformIntegrable f p μ) (hg : UniformIntegrable g p μ) (hp : 1 ≤ p) :
    UniformIntegrable (f - g) p μ := by
  obtain ⟨Cf, hCf⟩ := hf.2.2
  obtain ⟨Cg, hCg⟩ := hg.2.2
  refine ⟨fun i ↦ (hf.aestronglyMeasurable i).sub (hg.aestronglyMeasurable i),
    hf.unifIntegrable.sub hg.unifIntegrable hp hf.aestronglyMeasurable hg.aestronglyMeasurable,
    Cf + Cg, fun i ↦ ?_⟩
  rw [ENNReal.coe_add]
  exact (eLpNorm_sub_le (hf.aestronglyMeasurable i) (hg.aestronglyMeasurable i) hp).trans
    (add_le_add (hCf i) (hCg i))

/-- An almost everywhere strongly measurable family is uniformly integrable if each member's
norm is almost everywhere bounded by the norm of some member of a uniformly integrable
family. The same small-set and global seminorm bounds apply to the dominated family. -/
theorem of_ae_norm_le [NormedAddCommGroup γ] {g : κ → α → γ}
    (hf : UniformIntegrable f p μ) (hg : ∀ j, AEStronglyMeasurable (g j) μ)
    (hdom : ∀ j, ∃ i, ∀ᵐ x ∂μ, ‖g j x‖ ≤ ‖f i x‖) : UniformIntegrable g p μ := by
  obtain ⟨C, hC⟩ := hf.2.2
  refine ⟨hg, ?_, C, fun j ↦ ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hf.unifIntegrable hε
    refine ⟨δ, hδ, fun j s hs hμs ↦ ?_⟩
    obtain ⟨i, hi⟩ := hdom j
    have hindicator : ∀ᵐ x ∂μ, ‖s.indicator (g j) x‖ ≤ ‖s.indicator (f i) x‖ := by
      filter_upwards [hi] with x hx
      by_cases hxs : x ∈ s
      · simpa only [Set.indicator_of_mem hxs] using hx
      · simp [hxs]
    exact (eLpNorm_mono_ae hindicator).trans (hbound i s hs hμs)
  · obtain ⟨i, hi⟩ := hdom j
    exact (eLpNorm_mono_ae hi).trans (hC i)

/-- Applying a measurable set indicator to each member of a uniformly integrable family
preserves uniform integrability at the same exponent, even when the sets vary with the index. -/
theorem indicator_family {s : ι → Set α}
    (hf : UniformIntegrable f p μ) (hs : ∀ i, MeasurableSet (s i)) :
    UniformIntegrable (fun i ↦ (s i).indicator (f i)) p μ := by
  refine hf.of_ae_norm_le (fun i ↦ (hf.aestronglyMeasurable i).indicator (hs i)) fun i ↦ ?_
  refine ⟨i, Filter.Eventually.of_forall fun x ↦ ?_⟩
  by_cases hx : x ∈ s i <;> simp [hx]

/-- Restricting the measure to a set preserves uniform integrability at the same exponent. -/
theorem restrict (hf : UniformIntegrable f p μ) (s : Set α) :
    UniformIntegrable f p (μ.restrict s) := by
  refine ⟨fun i ↦ (hf.aestronglyMeasurable i).mono_measure Measure.restrict_le_self,
    hf.unifIntegrable.restrict s, ?_⟩
  rcases hf.2.2 with ⟨C, hC⟩
  refine ⟨C, fun i ↦ ?_⟩
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC i)

end UniformIntegrable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite set of integrable real-valued functions is uniformly integrable at exponent `1`.
The family is indexed by the subtype of the set, and integrability gives `MemLp` at exponent
`1` for each member. -/
theorem _root_.Set.Finite.uniformIntegrable (μ : Measure Ω) {F : Set (Ω → ℝ)}
    (hF_fin : F.Finite) (hF_int : ∀ f ∈ F, Integrable f μ) :
    UniformIntegrable ((↑) : F → Ω → ℝ) 1 μ := by
  have : Finite F := Set.finite_coe_iff.mpr hF_fin
  refine uniformIntegrable_finite le_rfl (by simp) fun f ↦ ?_
  exact memLp_one_iff_integrable.mpr (hF_int f f.2)

namespace UniformIntegrable

/-- All pairwise sums from two uniformly integrable sets of real-valued functions form a
uniformly integrable family at exponent `1`. -/
theorem add_sets (μ : Measure Ω) {F G : Set (Ω → ℝ)}
    (hF : UniformIntegrable ((↑) : F → Ω → ℝ) 1 μ)
    (hG : UniformIntegrable ((↑) : G → Ω → ℝ) 1 μ) :
    UniformIntegrable (fun fg : F × G ↦ (fg.1 : Ω → ℝ) + (fg.2 : Ω → ℝ)) 1 μ :=
  (hF.comp (Prod.fst : F × G → F)).add (hG.comp (Prod.snd : F × G → G)) le_rfl

/-- All ordered pairwise differences from two uniformly integrable sets of real-valued
functions form a uniformly integrable family at exponent `1`. -/
theorem sub_sets (μ : Measure Ω) {F G : Set (Ω → ℝ)}
    (hF : UniformIntegrable ((↑) : F → Ω → ℝ) 1 μ)
    (hG : UniformIntegrable ((↑) : G → Ω → ℝ) 1 μ) :
    UniformIntegrable (fun fg : F × G ↦ (fg.1 : Ω → ℝ) - (fg.2 : Ω → ℝ)) 1 μ :=
  (hF.comp (Prod.fst : F × G → F)).sub (hG.comp (Prod.snd : F × G → G)) le_rfl

/-- Taking pointwise absolute values of a uniformly integrable set of real-valued functions
preserves uniform integrability at exponent `1`, since each function retains its pointwise norm. -/
theorem abs_set (μ : Measure Ω) {F : Set (Ω → ℝ)}
    (hF : UniformIntegrable ((↑) : F → Ω → ℝ) 1 μ) :
    UniformIntegrable (fun f : F ↦ |(f : Ω → ℝ)|) 1 μ := by
  refine hF.of_ae_norm_le (fun f ↦ ?_) (fun f ↦ ⟨f, ?_⟩)
  · have habs : |(f : Ω → ℝ)| = (fun x ↦ |(f : Ω → ℝ) x|) :=
      funext fun x ↦ Pi.abs_apply (f : Ω → ℝ) x
    rw [habs]
    simpa only [Real.norm_eq_abs] using (hF.aestronglyMeasurable f).norm
  · exact Filter.Eventually.of_forall fun x ↦ by simp [Pi.abs_apply, Real.norm_eq_abs]

/-- A set of almost everywhere strongly measurable real-valued functions is uniformly
integrable at exponent `1` if each member is pointwise dominated in absolute value by some
member of a uniformly integrable set. -/
theorem of_abs_dominated_set (μ : Measure Ω) {F G : Set (Ω → ℝ)}
    (hF : UniformIntegrable ((↑) : F → Ω → ℝ) 1 μ)
    (hG_meas : ∀ g ∈ G, AEStronglyMeasurable g μ)
    (hdom : ∀ g ∈ G, ∃ f ∈ F, ∀ x, |g x| ≤ |f x|) :
    UniformIntegrable ((↑) : G → Ω → ℝ) 1 μ := by
  refine hF.of_ae_norm_le (fun g ↦ hG_meas g g.2) fun g ↦ ?_
  obtain ⟨f, hf, hfg⟩ := hdom g g.2
  exact ⟨⟨f, hf⟩, Filter.Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using hfg x⟩

end UniformIntegrable

end FamilyOperations

/-- On a set of finite measure, a uniformly integrable sequence of integrable real-valued
functions converging almost everywhere on that set to an integrable function has convergent
set integrals, with limit the set integral of the limiting function. -/
theorem tendsto_setIntegral_of_uniformIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {s : Set Ω}
    (hμs : μ s < ⊤) (hf_UI : UniformIntegrable f 1 μ) (hfi : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ)
    (hfg :
      ∀ᵐ ω ∂(μ.restrict s), Filter.Tendsto (fun n ↦ f n ω) Filter.atTop (nhds (g ω))) :
    Filter.Tendsto (fun n ↦ ∫ ω, f n ω ∂(μ.restrict s)) Filter.atTop
      (nhds (∫ ω, g ω ∂(μ.restrict s))) := by
  have hfinite : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs.ne
  have hf_UI_restrict := hf_UI.restrict s
  have hg_mem : MemLp g 1 (μ.restrict s) :=
    memLp_one_iff_integrable.2 hg.restrict
  have hLp :
      Filter.Tendsto (fun n ↦ eLpNorm (f n - g) 1 (μ.restrict s)) Filter.atTop (nhds 0) :=
    @MeasureTheory.tendsto_Lp_finite_of_tendsto_ae Ω ℝ mΩ (μ.restrict s) _ 1 hfinite
      le_rfl (by simp) f g
      (fun n ↦ (hfi n).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      hg_mem hf_UI_restrict.unifIntegrable hfg
  -- Once the restricted family converges in `L¹`, the restricted integrals converge as well.
  exact MeasureTheory.tendsto_integral_of_L1' g hg.restrict.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n ↦ (hfi n).restrict) hLp
section IntegralConvergence

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Convergence in L¹ implies convergence of integrals over any fixed set. -/
lemma tendsto_restrictedIntegral_of_tendsto_L1
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {s : Set Ω}
    (hg : Integrable g μ) (hfi : ∀ n, Integrable (f n) μ)
    (hL1 : Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - g ω) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω in s, f n ω ∂μ) atTop (𝓝 (∫ ω in s, g ω ∂μ)) := by
  have hL1_restrict :
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - g ω) 1 (μ.restrict s)) atTop (𝓝 0) := by
    -- Proof comment: restricting the measure can only decrease the `L¹` seminorm of the
    -- difference, so the restricted seminorm still tends to zero.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
  -- Proof comment: after transferring the `L¹` convergence to `μ.restrict s`, continuity of the
  -- integral on `L¹` yields convergence of the restricted integrals.
  exact tendsto_integral_of_L1' g hg.restrict.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n ↦ (hfi n).restrict) hL1_restrict

/-- A family with integrable squares and a common upper bound on their integrals is
uniformly integrable in L¹ over a finite measure. -/
lemma uniformIntegrable_one_of_integrable_sq_bdd [IsFiniteMeasure μ]
    {ι : Type*} {f : ι → Ω → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hf_sq : ∀ i, Integrable (fun ω ↦ (f i ω) ^ 2) μ)
    {B : ℝ} (_hB_nonneg : 0 ≤ B)
    (hB : ∀ i, ∫ ω, (f i ω) ^ 2 ∂μ ≤ B) :
    UniformIntegrable f 1 μ := by
  have hLp (i : ι) : MemLp (f i) 2 μ :=
    (memLp_two_iff_integrable_sq (hf_meas i)).2 (hf_sq i)
  refine uniformIntegrable_of_bounded_memLp_family_of_one_lt μ (p := 2)
    (by norm_num) (by simpa using hLp) ⟨(Real.sqrt B).toNNReal, ?_⟩
  intro i
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
  exact eLpNorm_two_le_of_integral_sq_le μ (hLp i) (hB i)

/-- For a uniformly integrable sequence over a finite measure, almost-sure convergence
implies convergence of the integrals. -/
lemma tendsto_integral_of_uniformIntegrable_of_tendsto_ae
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hUI : UniformIntegrable f 1 μ)
    (hfg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n ↦ (∫ ω, f n ω ∂μ)) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hg_int : Integrable g μ := hUI.integrable_of_ae_tendsto hfg
  have hL1 :
      Tendsto (fun n ↦ eLpNorm (f n - g) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf_meas
      (memLp_one_iff_integrable.2 hg_int) hUI.2.1 hfg
  -- Proof comment: once the difference tends to zero in `L¹`, continuity of the Bochner integral
  -- gives convergence of expectations.
  exact tendsto_integral_of_L1' g hg_int.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n ↦ (hUI.memLp n).integrable le_rfl) hL1

end IntegralConvergence

end MeasureTheory
