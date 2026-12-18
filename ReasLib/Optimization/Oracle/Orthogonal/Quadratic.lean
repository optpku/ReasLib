/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Intermediate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The printed logarithmic coefficient through a quadratic number of queries
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {n d T : ℕ}

private theorem short_block (hn : 0 < n) (ht : (T:ℝ) < 0.42*(n:ℝ)^2)
    (hd : capacity (n-1) n d ≤ T) : d ≤ n-1 := by
  by_contra! hf
  have hm : n-1 < n := by omega
  have hmono : StrictMono (capacity (n-1) n) :=
    strictMono_nat_of_lt_succ fun j => (capacity_next hm j).1
  have hh := (hmono.monotone (show n ≤ d by omega)).trans hd
  have he := capacity_early hm (show n ≤ n-1+1 by omega)
  have hu : n*(n-1) ≤ n*n := Nat.mul_le_mul_left n (by omega)
  have hl : (n:ℝ)^2 ≤ 2*T := by
    have hx : n^2 ≤ 2*T := by nlinarith
    exact_mod_cast hx
  linarith only [hl,ht,sq_nonneg (n:ℝ)]

private theorem short_time {n d t l : ℝ}
    (hn : 10 ≤ n) (hu : n ≤ 48) (hd : 4 ≤ d) (hd' : d ≤ n)
    (ht : 2*d*n - d*(d-1) ≤ 2*t) (ht' : t < 0.42*n^2)
    (hl : (l = 0.41 ∧ n ≤ 34) ∨ (l = 0.56 ∧ 35 ≤ n)) :
    n*(l+d*0.694) ≤ t := by
  have hb : d ≤ 0.6*n - 0.5 := by
    by_contra! h
    have hx := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2*n+1-d-(0.6*n-0.5) by linarith)
    linarith only [ht, ht', hx, hn]
  have h₁ := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hb)
  have h₂ := mul_nonneg (show 0 ≤ 1.25-0.006*n by linarith) (sub_nonneg.mpr hb)
  rcases hl with ⟨rfl,h⟩|⟨rfl,h⟩
  · linarith only [ht,h₁,h₂,hn,sq_nonneg (n-10)]
  · linarith only [ht,h₁,h₂,h,sq_nonneg (n-35)]

private theorem short_intercept (hn : n ≤ 48) :
    ∃ z l : ℝ, 0 < z ∧ Real.sqrt n ≤ z * 1 ∧ Real.log (z*2/(8*1)) ≤ l ∧
      ((l = 0.41 ∧ (n:ℝ) ≤ 34) ∨ (l = 0.56 ∧ (35:ℝ) ≤ n)) := by
  by_cases h : n ≤ 34
  · have hh : (n:ℝ) ≤ 34 := by exact_mod_cast h
    refine ⟨6,0.41,by norm_num, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩,
      ?_, Or.inl ⟨rfl,hh⟩⟩
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.41) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hh : (n:ℝ) ≤ 48 := by exact_mod_cast hn
  refine ⟨7,0.56,by norm_num, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩, ?_,
    Or.inr ⟨rfl,by exact_mod_cast (show 35 ≤ n by omega)⟩⟩
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.56) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- No fixed minimum dimension is needed in this range of precisions. -/
theorem Accurate.small_range (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (he : 0 < ε) (h : Accurate p R M ε T) (hu : Fintype.card ι ≤ 48)
    (ht : 4 * Fintype.card ι ≤ T) (hs : (T:ℝ) < 0.42 * (Fintype.card ι : ℝ)^2) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  let n := Fintype.card ι
  have ht' : 4 * (n:ℝ) ≤ T := by exact_mod_cast ht
  change (T:ℝ) < 0.42 * (n:ℝ)^2 at hs
  have hn : 10 ≤ n := by
    by_contra! h'
    have h'' : (n:ℝ) ≤ 9 := by exact_mod_cast (show n ≤ 9 by omega)
    linarith only [hs,ht',mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h''),
      Nat.cast_nonneg (α := ℝ) n]
  have h₀ : n-1 < n := by omega
  obtain ⟨d,hl,hhi⟩ := capacity_count h₀ T
  have hd := short_block (by omega) hs hl
  obtain ⟨z,l,hz,hrz,hlog,hz'⟩ := short_intercept hu
  have hp := Accurate.short_price p hr hm h₀ hd hhi h
  have hp' := hp.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
    (by positivity : 0 ≤ ε * Real.sqrt (Fintype.card ι)))
  have hb := log_price (a := 1) hm hr he zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) hz hrz (by simpa using hp') hlog log_two (d := d)
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans ?_
  by_cases h₄ : 4 ≤ d
  · have hcast : 2*(d:ℝ)*n - d*(d-1:ℝ) ≤ 2*T := by
      have hh := capacity_early h₀ (show d ≤ n-1+1 by omega)
      have hx : 2*d*n ≤ 2*T + d*(d-1) := by omega
      rw [sub_le_iff_le_add, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ d)]
      exact_mod_cast hx
    exact short_time (by exact_mod_cast hn) (by exact_mod_cast hu)
      (by exact_mod_cast h₄) (by exact_mod_cast (show d ≤ n by omega)) hcast hs hz'
  have hh : (d:ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
  have hv : l + 0.694*d ≤ 4 := by rcases hz' with h|h <;> linarith [h.1]
  rw [mul_comm (d:ℝ)]
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)).trans (by rwa [mul_comm])

end ValueAdversary.Orthogonal
