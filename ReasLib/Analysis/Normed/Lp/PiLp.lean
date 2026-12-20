/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Ziyu Wang, Zaiwen Wen, Yifan Bai, Yijie Wang, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.MeanInequalities
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Analysis.Normed.Operator.Basic
public import ReasLib.Analysis.MetricSpace.Sequence
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Data.Real.Positive
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Norms and metrics on finite ℓᵖ products

Finite `PiLp` norms have coordinate power-sum formulas and satisfy Hölder's
inequality. On real tuples, the taxicab, Euclidean, and supremum metrics admit
explicit comparison constants and give equivalent notions of sequence convergence.

For a dependent product, scaling each component by the square root of its positive
weight turns the weighted ℓ² norm into the ordinary product norm. Repeating a
vector in every block scales its norm by the square root of the number of blocks.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 1, 11, and 12.
* Terence Tao, *Analysis II*, Chapter 1, Section 1.1.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 9.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

namespace PiLp

open scoped BigOperators ENNReal

universe u

variable {ι : Type u} [Fintype ι]

/-- The Euclidean product norm of a finite dependent family is at most the square root
of the number of coordinates times its supremum norm. -/
public theorem norm_toLp_two_le_sqrt_card_mul
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] (x : (i : ι) → E i) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have hright : 0 ≤ Real.sqrt (Fintype.card ι) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by simp

/-- The squared supremum norm of a finite real vector is at most the sum of its squared
coordinates. -/
public theorem norm_sq_le_sum_sq (n : ℕ) (z : Fin n → ℝ) :
    ‖z‖ ^ (2 : ℕ) ≤ ∑ i, (z i) ^ (2 : ℕ) := by
  have hsum : 0 ≤ ∑ i, (z i) ^ (2 : ℕ) :=
    Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have hnorm : ‖z‖ ≤ Real.sqrt (∑ i, (z i) ^ (2 : ℕ)) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hsum, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  simpa only [Real.sq_sqrt hsum] using
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hnorm

/-- Hölder's inequality for finite real families: for `1 ≤ p`, the sum of the absolute
coordinate products is bounded by the product of the `ℓ^p` norm of `x` and the `ℓ^{p*}`
norm of `y`, where `p* = p.conjExponent`. -/
public theorem sum_abs_mul_le_norm_mul_norm
    (p : ENNReal) (hp : 1 ≤ p) (x y : ι → ℝ) :
    ∑ i, |x i * y i| ≤ ‖WithLp.toLp p x‖ * ‖WithLp.toLp p.conjExponent y‖ := by
  have hx₁ : ‖WithLp.toLp 1 x‖ = ∑ i, |x i| := by
    simpa [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 x)
  have hy₁ : ‖WithLp.toLp 1 y‖ = ∑ i, |y i| := by
    simpa [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 y)
  rcases hp.eq_or_lt with rfl | hp'
  · calc
      ∑ i, |x i * y i| = ∑ i, |x i| * |y i| := by simp [abs_mul]
      _ ≤ ∑ i, |x i| * ‖WithLp.toLp ∞ y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ∞ y) i)
          (abs_nonneg (x i))
      _ = (∑ i, |x i|) * ‖WithLp.toLp ∞ y‖ := by rw [Finset.sum_mul]
      _ = ‖WithLp.toLp 1 x‖ * ‖WithLp.toLp ∞ y‖ := by rw [← hx₁]
      _ = ‖WithLp.toLp 1 x‖ * ‖WithLp.toLp (ENNReal.conjExponent 1) y‖ := by
        rw [show ENNReal.conjExponent 1 = ∞ by simp [ENNReal.conjExponent]]
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · calc
        ∑ i, |x i * y i| = ∑ i, |x i| * |y i| := by simp [abs_mul]
        _ ≤ ∑ i, ‖WithLp.toLp ∞ x‖ * |y i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ∞ x) i)
            (abs_nonneg (y i))
        _ = ‖WithLp.toLp ∞ x‖ * ∑ i, |y i| := by rw [Finset.mul_sum]
        _ = ‖WithLp.toLp ∞ x‖ * ‖WithLp.toLp 1 y‖ := by rw [hy₁]
        _ = ‖WithLp.toLp ∞ x‖ * ‖WithLp.toLp (ENNReal.conjExponent ∞) y‖ := by
          rw [show ENNReal.conjExponent ∞ = 1 by simp [ENNReal.conjExponent]]
    · have hp_toReal : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp'
      have hpq : p.toReal.HolderConjugate p.conjExponent.toReal :=
        @ENNReal.HolderConjugate.toReal p p.conjExponent hp_toReal
          (ENNReal.HolderConjugate.conjExponent hp'.le)
      have hx :
          ‖WithLp.toLp p x‖ = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_eq_sum (lt_trans zero_lt_one hp_toReal) (WithLp.toLp p x)
      have hy :
          ‖WithLp.toLp p.conjExponent y‖ =
            (∑ i, |y i| ^ p.conjExponent.toReal) ^ (1 / p.conjExponent.toReal) := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_eq_sum hpq.symm.pos (WithLp.toLp p.conjExponent y)
      calc
        ∑ i, |x i * y i| = ∑ i, |x i| * |y i| := by simp [abs_mul]
        _ ≤ (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) *
              (∑ i, |y i| ^ p.conjExponent.toReal) ^ (1 / p.conjExponent.toReal) := by
          simpa using
            (Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |x i|) (fun i ↦ |y i|) hpq)
        _ = ‖WithLp.toLp p x‖ * ‖WithLp.toLp p.conjExponent y‖ := by rw [hx, hy]

end PiLp

namespace WithLp

/-- For a finite family `x : Fin n → ℝ` of real numbers and `p : ℝ` with `1 ≤ p`, the `l_p`
norm of the `PiLp (ENNReal.ofReal p)` copy of `x` is the coordinate power mean
`(∑ i, |x i| ^ p) ^ (1 / p)`. -/
public theorem norm_toLp_eq_sum_abs_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  simpa [PiLp.toLp_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
    (PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0)
      (WithLp.toLp (ENNReal.ofReal p) x))

/-- For a finite family `u : Fin m → E i` of vectors in normed spaces and `p : ℝ` with `1 ≤ p`,
the `l_p` norm of the `PiLp (ENNReal.ofReal p)` copy of `u` is the coordinate power mean
`(∑ i, ‖u i‖ ^ p) ^ (1 / p)`. -/
public theorem norm_toLp_eq_sum_component_norm_rpow {m : ℕ} {p : ℝ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (hp : 1 ≤ p) (u : ∀ i : Fin m, E i) :
    ‖WithLp.toLp (ENNReal.ofReal p) u‖ = (∑ i, ‖u i‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  simpa [PiLp.toLp_apply, ENNReal.toReal_ofReal hp0.le] using
    (PiLp.norm_eq_sum
      (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0)
      (WithLp.toLp (ENNReal.ofReal p) u))

end WithLp

@[expose] public section

/-- The taxicab distance on real coordinate functions is the sum of their absolute coordinate differences. -/
def taxicabMetric (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.sum (fun i => |x i - y i|)

/-- The Euclidean distance on real coordinate functions is the square root of the sum of squared absolute coordinate differences. -/
noncomputable def l2Distance (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  Real.sqrt (Finset.univ.sum (fun i => |x i - y i| ^ (2 : ℕ)))

/-- The Euclidean coordinate distance is at most the taxicab distance. -/
lemma l2Distance_le_taxicabMetric (n : ℕ) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ taxicabMetric n x y := by
  unfold l2Distance taxicabMetric
  apply (Real.sqrt_le_iff).2
  refine And.intro ?_ ?_
  · exact Finset.sum_nonneg (fun i hi => abs_nonneg (x i - y i))
  · exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg (x i - y i))

/-- The taxicab distance in dimension n is at most the square root of n times the Euclidean distance. -/
lemma taxicabMetric_le_sqrt_n_mul_l2Distance (n : ℕ) (x y : Fin n → ℝ) :
    taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y := by
  classical
  have h :=
    (Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
      (f := fun i : Fin n => |x i - y i|)
      (g := fun _ : Fin n => (1 : ℝ)))
  simpa [taxicabMetric, l2Distance, mul_comm, mul_left_comm, mul_assoc] using h

/-- The supremum coordinate distance is the real supremum of the absolute coordinate differences, with value zero in dimension zero. -/
noncomputable def supNormMetric (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin n => |x i - y i|))

/-- Each absolute coordinate difference is bounded by the supremum coordinate distance. -/
lemma abs_sub_le_supNormMetric (n : ℕ) (x y : Fin n → ℝ) :
    ∀ i : Fin n, |x i - y i| ≤ supNormMetric n x y := by
  intro i
  unfold supNormMetric
  have hbdd : BddAbove (Set.range (fun i : Fin n => |x i - y i|)) :=
    (Set.finite_range _).bddAbove
  exact le_csSup hbdd ⟨i, rfl⟩

/-- The supremum coordinate distance in positive dimension is nonnegative. -/
lemma supNormMetric_nonneg (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    0 ≤ supNormMetric n x y := by
  have h0 : (0 : ℕ) < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hle :
      |x ⟨0, h0⟩ - y ⟨0, h0⟩| ≤ supNormMetric n x y :=
    abs_sub_le_supNormMetric n x y ⟨0, h0⟩
  exact le_trans (abs_nonneg (x ⟨0, h0⟩ - y ⟨0, h0⟩)) hle

/-- Each absolute coordinate difference is bounded by the Euclidean coordinate distance. -/
lemma abs_sub_le_l2Distance (n : ℕ) (x y : Fin n → ℝ) :
    ∀ i : Fin n, |x i - y i| ≤ l2Distance n x y := by
  intro i
  unfold l2Distance
  apply Real.le_sqrt_of_sq_le
  apply Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun j : Fin n => |x j - y j| ^ (2 : ℕ))
  · intro j hj
    exact sq_nonneg (|x j - y j|)
  · exact Finset.mem_univ i

/-- The Euclidean distance in positive dimension is bounded by the square root of the dimension times the supremum distance. -/
lemma l2Distance_le_sqrt_n_mul_supNormMetric
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ Real.sqrt (n : ℝ) * supNormMetric n x y := by
  classical
  have hs : 0 ≤ supNormMetric n x y := supNormMetric_nonneg n hn x y
  unfold l2Distance
  apply (Real.sqrt_le_iff).2
  refine And.intro ?_ ?_
  · exact mul_nonneg (Real.sqrt_nonneg _) hs
  · have hpoint : ∀ i : Fin n,
        |x i - y i| ^ (2 : ℕ) ≤ (supNormMetric n x y) ^ (2 : ℕ) := by
      intro i
      have hle : |x i - y i| ≤ supNormMetric n x y :=
        abs_sub_le_supNormMetric n x y i
      have hmul :
          |x i - y i| * |x i - y i| ≤
            supNormMetric n x y * supNormMetric n x y :=
        mul_le_mul hle hle (abs_nonneg (x i - y i)) hs
      simpa [pow_two] using hmul
    have hsum :
        Finset.univ.sum (fun i : Fin n => |x i - y i| ^ (2 : ℕ)) ≤
          Finset.univ.sum (fun _ : Fin n => (supNormMetric n x y) ^ (2 : ℕ)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpoint i
    have hsum' :
        Finset.univ.sum (fun _ : Fin n => (supNormMetric n x y) ^ (2 : ℕ)) =
          (n : ℝ) * (supNormMetric n x y) ^ (2 : ℕ) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsqrt_sq :
        (Real.sqrt (n : ℝ) * supNormMetric n x y) ^ (2 : ℕ) =
          (n : ℝ) * (supNormMetric n x y) ^ (2 : ℕ) := by
      calc
        (Real.sqrt (n : ℝ) * supNormMetric n x y) ^ (2 : ℕ) =
            (Real.sqrt (n : ℝ) ^ (2 : ℕ)) *
              (supNormMetric n x y) ^ (2 : ℕ) := by
          simp [mul_pow]
        _ = (n : ℝ) * (supNormMetric n x y) ^ (2 : ℕ) := by
          simp [Real.sq_sqrt hnnonneg]
    calc
      Finset.univ.sum (fun i : Fin n => |x i - y i| ^ (2 : ℕ)) ≤
          (n : ℝ) * (supNormMetric n x y) ^ (2 : ℕ) := by
        calc
          Finset.univ.sum (fun i : Fin n => |x i - y i| ^ (2 : ℕ)) ≤
              Finset.univ.sum (fun _ : Fin n => (supNormMetric n x y) ^ (2 : ℕ)) := hsum
          _ = (n : ℝ) * (supNormMetric n x y) ^ (2 : ℕ) := hsum'
      _ = (Real.sqrt (n : ℝ) * supNormMetric n x y) ^ (2 : ℕ) := by
        symm
        exact hsqrt_sq

/-- The Euclidean distance is bounded by the taxicab distance, which is bounded by the square root of the positive dimension times the Euclidean distance. -/
theorem l2Distance_le_l1Distance_le_sqrt_n_l2Distance
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ taxicabMetric n x y ∧
      taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y := by
  constructor
  · exact l2Distance_le_taxicabMetric n x y
  · exact taxicabMetric_le_sqrt_n_mul_l2Distance n x y

/-- In positive dimension, the supremum distance lies between the Euclidean distance divided by the square root of the dimension and the Euclidean distance. -/
theorem one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    (1 / Real.sqrt (n : ℝ)) * l2Distance n x y ≤ supNormMetric n x y ∧
      supNormMetric n x y ≤ l2Distance n x y := by
  classical
  constructor
  · have hmain :
        l2Distance n x y ≤ Real.sqrt (n : ℝ) * supNormMetric n x y :=
      l2Distance_le_sqrt_n_mul_supNormMetric n hn x y
    have hnpos : 0 < (n : ℝ) :=
      (Nat.cast_pos).2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := (Real.sqrt_pos).2 hnpos
    have hdiv :
        l2Distance n x y / Real.sqrt (n : ℝ) ≤ supNormMetric n x y := by
      apply (div_le_iff₀' hsqrt_pos).2
      exact hmain
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using hdiv
  · unfold supNormMetric
    have hnonempty :
        (Set.range (fun i : Fin n => |x i - y i|)).Nonempty :=
      Set.range_nonempty_iff_nonempty.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩⟩
    apply csSup_le hnonempty
    intro b hb
    rcases hb with ⟨i, rfl⟩
    exact abs_sub_le_l2Distance n x y i

/-- For finite real coordinate functions, convergence in the taxicab, Euclidean, and supremum distances is equivalent to coordinatewise real convergence, including dimension zero. -/
theorem equiv_l1_l2_linf_convergence_Rn
    (n : ℕ) (m : ℕ) (x : ℕ → Fin n → ℝ) (x0 : Fin n → ℝ) :
    (SeqConvergesFromWith (l2Distance n) x m x0 ↔
      SeqConvergesFromWith (taxicabMetric n) x m x0) ∧
    (SeqConvergesFromWith (taxicabMetric n) x m x0 ↔
      SeqConvergesFromWith (supNormMetric n) x m x0) ∧
    (SeqConvergesFromWith (supNormMetric n) x m x0 ↔
      ∀ j : Fin n, RealSeqConvergesFrom (fun k => x k j) m (x0 j)) := by
  cases n with
  | zero =>
      have h_l2 : SeqConvergesFromWith (l2Distance 0) x m x0 := by
        unfold SeqConvergesFromWith
        intro ε hε
        refine ⟨m, le_rfl, ?_⟩
        intro n hn
        have hε' : 0 ≤ ε := le_of_lt hε
        simpa [l2Distance] using hε'
      have h_l1 : SeqConvergesFromWith (taxicabMetric 0) x m x0 := by
        unfold SeqConvergesFromWith
        intro ε hε
        refine ⟨m, le_rfl, ?_⟩
        intro n hn
        have hε' : 0 ≤ ε := le_of_lt hε
        simpa [taxicabMetric] using hε'
      have h_linf : SeqConvergesFromWith (supNormMetric 0) x m x0 := by
        unfold SeqConvergesFromWith
        intro ε hε
        refine ⟨m, le_rfl, ?_⟩
        intro n hn
        have hε' : 0 ≤ ε := le_of_lt hε
        simpa [supNormMetric] using hε'
      have h_coord :
          ∀ j : Fin 0, RealSeqConvergesFrom (fun k => x k j) m (x0 j) := by
        intro j
        exact (Fin.elim0 j)
      refine And.intro ?_ ?_
      · constructor
        · intro h
          exact h_l1
        · intro h
          exact h_l2
      · refine And.intro ?_ ?_
        · constructor
          · intro h
            exact h_linf
          · intro h
            exact h_l1
        · constructor
          · intro h
            exact h_coord
          · intro h
            exact h_linf
  | succ n' =>
      have hn : 1 ≤ Nat.succ n' := Nat.succ_le_succ (Nat.zero_le n')
      have hnpos : 0 < (Nat.succ n' : ℝ) := (Nat.cast_pos).2 (Nat.succ_pos n')
      have hsqrt_pos : 0 < Real.sqrt (Nat.succ n' : ℝ) := (Real.sqrt_pos).2 hnpos
      have h_l2_l1 :
          SeqConvergesFromWith (l2Distance (Nat.succ n')) x m x0 ↔
            SeqConvergesFromWith (taxicabMetric (Nat.succ n')) x m x0 := by
        constructor
        · intro h2
          have hle :
              ∀ u v, taxicabMetric (Nat.succ n') u v ≤
                Real.sqrt (Nat.succ n' : ℝ) * l2Distance (Nat.succ n') u v :=
            taxicabMetric_le_sqrt_n_mul_l2Distance (Nat.succ n')
          exact
            seqConvergesFromWith_of_le_mul (C := Real.sqrt (Nat.succ n' : ℝ)) hsqrt_pos hle h2
        · intro h1
          have hle :
              ∀ u v, l2Distance (Nat.succ n') u v ≤
                taxicabMetric (Nat.succ n') u v :=
            l2Distance_le_taxicabMetric (Nat.succ n')
          exact seqConvergesFromWith_of_le hle h1
      have h_l2_linf :
          SeqConvergesFromWith (l2Distance (Nat.succ n')) x m x0 ↔
            SeqConvergesFromWith (supNormMetric (Nat.succ n')) x m x0 := by
        constructor
        · intro h2
          have hle :
              ∀ u v, supNormMetric (Nat.succ n') u v ≤
                l2Distance (Nat.succ n') u v := by
            intro u v
            exact
              csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨⟨0, Nat.succ_pos n'⟩⟩)
                (by rintro _ ⟨i, rfl⟩; exact abs_sub_le_l2Distance _ u v i)
          exact seqConvergesFromWith_of_le hle h2
        · intro hsup
          have hle :
              ∀ u v, l2Distance (Nat.succ n') u v ≤
                Real.sqrt (Nat.succ n' : ℝ) * supNormMetric (Nat.succ n') u v := by
            intro u v
            exact l2Distance_le_sqrt_n_mul_supNormMetric (Nat.succ n') hn u v
          exact
            seqConvergesFromWith_of_le_mul (C := Real.sqrt (Nat.succ n' : ℝ)) hsqrt_pos hle hsup
      have h_l1_linf :
          SeqConvergesFromWith (taxicabMetric (Nat.succ n')) x m x0 ↔
            SeqConvergesFromWith (supNormMetric (Nat.succ n')) x m x0 := by
        constructor
        · intro h1
          have h2 : SeqConvergesFromWith (l2Distance (Nat.succ n')) x m x0 :=
            h_l2_l1.mpr h1
          exact h_l2_linf.mp h2
        · intro hsup
          have h2 : SeqConvergesFromWith (l2Distance (Nat.succ n')) x m x0 :=
            h_l2_linf.mpr hsup
          exact h_l2_l1.mp h2
      have h_linf_coord :
          SeqConvergesFromWith (supNormMetric (Nat.succ n')) x m x0 ↔
            ∀ j : Fin (Nat.succ n'), RealSeqConvergesFrom (fun k => x k j) m (x0 j) := by
        constructor
        · intro hsup j
          unfold RealSeqConvergesFrom
          intro ε hε
          rcases hsup ε hε with ⟨N, hNm, hbound⟩
          refine ⟨N, hNm, ?_⟩
          intro n hn
          have hle :
              |x n j - x0 j| ≤ supNormMetric (Nat.succ n') (x n) x0 :=
            abs_sub_le_supNormMetric (Nat.succ n') (x n) x0 j
          have hle' :
              |x0 j - x n j| ≤ supNormMetric (Nat.succ n') (x n) x0 := by
            simpa [abs_sub_comm] using hle
          exact le_trans hle' (hbound n hn)
        · intro hcoord
          unfold SeqConvergesFromWith
          intro ε hε
          have hcoord' :
              ∀ j : Fin (Nat.succ n'), ∃ Nj ≥ m, ∀ k ≥ Nj, |x0 j - x k j| ≤ ε := by
            intro j
            have hj := hcoord j
            unfold RealSeqConvergesFrom at hj
            exact hj ε hε
          have hevent : ∀ᶠ k : ℕ in Filter.atTop, ∀ j : Fin (Nat.succ n'),
              |x0 j - x k j| ≤ ε := by
            apply Filter.eventually_all.mpr
            intro j
            rcases hcoord' j with ⟨Nj, _, hNj⟩
            exact Filter.eventually_atTop.mpr ⟨Nj, hNj⟩
          have hevent' := (Filter.eventually_ge_atTop m).and hevent
          rcases Filter.eventually_atTop.mp hevent' with ⟨N, hN⟩
          have hNm : m ≤ N := (hN N le_rfl).1
          have hbound : ∀ k ≥ N, ∀ j : Fin (Nat.succ n'), |x0 j - x k j| ≤ ε :=
            fun k hk => (hN k hk).2
          refine ⟨N, hNm, ?_⟩
          intro k hk
          have hnonempty :
              (Set.range (fun i : Fin (Nat.succ n') => |x k i - x0 i|)).Nonempty :=
            Set.range_nonempty_iff_nonempty.mpr ⟨⟨0, Nat.succ_pos n'⟩⟩
          have hbound' : ∀ i : Fin (Nat.succ n'), |x k i - x0 i| ≤ ε := by
            intro i
            have hki : |x0 i - x k i| ≤ ε := hbound k hk i
            simpa [abs_sub_comm] using hki
          unfold supNormMetric
          apply csSup_le hnonempty
          intro b hb
          rcases hb with ⟨i, rfl⟩
          exact hbound' i
      refine And.intro h_l2_l1 ?_
      refine And.intro h_l1_linf h_linf_coord

/-- In positive dimension, taxicab convergence is equivalent to simultaneous Euclidean and supremum convergence. -/
theorem l1_l2_linf_convergence_iff
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ → Fin n → ℝ) (x0 : Fin n → ℝ) :
    SeqConvergesFromWith (taxicabMetric n) x 1 x0 ↔
      (SeqConvergesFromWith (l2Distance n) x 1 x0 ∧
        SeqConvergesFromWith (supNormMetric n) x 1 x0) := by
  constructor
  · intro h
    have h2 : SeqConvergesFromWith (l2Distance n) x 1 x0 :=
      (equiv_l1_l2_linf_convergence_Rn n 1 x x0).1.mpr h
    have hi : SeqConvergesFromWith (supNormMetric n) x 1 x0 :=
      (equiv_l1_l2_linf_convergence_Rn n 1 x x0).2.1.mp h
    exact ⟨h2, hi⟩
  · rintro ⟨h2, hi⟩
    exact (equiv_l1_l2_linf_convergence_Rn n 1 x x0).1.mp h2

/-- The taxicab distance is the sum of absolute coordinate differences. -/
lemma taxicabMetric_eq_sum_abs_sub (n : ℕ) (x y : Fin n → ℝ) :
    taxicabMetric n x y = ∑ i, |x i - y i| := rfl

/-- The Euclidean coordinate distance is the square root of the sum of squared absolute differences. -/
lemma l2Distance_eq_sqrt_sum_sq (n : ℕ) (x y : Fin n → ℝ) :
    l2Distance n x y = Real.sqrt (∑ i, |x i - y i| ^ 2) := rfl

/-- The coordinate Euclidean distance is the square root of the self-dot product
of the difference vector. -/
lemma l2Distance_eq_sqrt_dotProduct (n : ℕ) (x y : Fin n → ℝ) :
    l2Distance n x y = Real.sqrt (dotProduct (x - y) (x - y)) := by
  rw [l2Distance_eq_sqrt_sum_sq, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, pow_two]; rfl

/-- The supremum coordinate distance is the real supremum of the range of absolute differences. -/
lemma supNormMetric_eq_sSup_range (n : ℕ) (x y : Fin n → ℝ) :
    supNormMetric n x y = sSup (Set.range (fun i => |x i - y i|)) := rfl

/-- The taxicab coordinate formula equals the canonical distance in the finite L1 product. -/
lemma taxicabMetric_eq_dist_toLp_one (n : ℕ) (x y : Fin n → ℝ) :
    taxicabMetric n x y = dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) := by
  simp [PiLp.dist_eq_of_L1, Real.dist_eq, taxicabMetric]

/-- The Euclidean coordinate formula equals the canonical distance in the finite L2 product. -/
lemma l2Distance_eq_dist_toLp_two (n : ℕ) (x y : Fin n → ℝ) :
    l2Distance n x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simp [PiLp.dist_eq_of_L2, Real.dist_eq, l2Distance]

/-- The supremum coordinate formula equals the canonical distance in the finite L-infinity product. -/
lemma supNormMetric_eq_dist_toLp_infty (n : ℕ) (x y : Fin n → ℝ) :
    supNormMetric n x y = dist (WithLp.toLp (⊤ : ENNReal) x) (WithLp.toLp (⊤ : ENNReal) y) := by
  rw [PiLp.dist_eq_iSup]
  rfl

end

open scoped BigOperators
open WithLp (toLp)

@[expose] public section

noncomputable section

universe u v

variable {ι : Type u} [Fintype ι] {E : ι → Type v}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/-- The weighted L² norm of a finite dependent family is the canonical L² norm after
componentwise rescaling by the square roots of strictly positive weights. -/
def compositeWeightedL2Norm (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) : ℝ :=
  ‖WithLp.toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i)‖

/-- Componentwise multiplication by square roots of strictly positive weights defines a
linear equivalence from a finite dependent product to its canonical L² product. -/
def compositeWeightedL2LinearEquivToPiLp (ω : ι → Set.Ioi (0 : ℝ)) :
    (∀ i, E i) ≃ₗ[ℝ] PiLp (2 : ENNReal) E where
  toFun u := toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i)
  invFun x i := (Real.sqrt (ω i : ℝ))⁻¹ • x i
  left_inv u := by
    ext i
    have hs : Real.sqrt (ω i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (ω i).2).ne'
    simp [hs]
  right_inv x := by
    ext i
    have hs : Real.sqrt (ω i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (ω i).2).ne'
    simp [hs]
  map_add' u w := by
    ext i
    simp [smul_add]
  map_smul' c u := by
    ext i
    simp [smul_smul, mul_comm]

/-- The norm of the square-root-weight rescaling equals the weighted L² norm. -/
theorem norm_compositeWeightedL2LinearEquivToPiLp_eq
    (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) :
    ‖compositeWeightedL2LinearEquivToPiLp ω u‖ = compositeWeightedL2Norm ω u :=
  rfl

omit [Fintype ι] in
/-- Rescaling a component by the square root of a positive weight multiplies its squared
norm by that weight. -/
lemma rescaledComponentNormSq
    (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) (i : ι) :
    ‖Real.sqrt (ω i : ℝ) • u i‖ ^ (2 : ℕ) = (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (le_of_lt (ω i).2)]

/-- The weighted L² norm is the square root of the weighted sum of squared component norms. -/
theorem compositeWeightedL2Norm_def (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) :
    compositeWeightedL2Norm ω u = √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) := by
  rw [compositeWeightedL2Norm, PiLp.norm_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => rescaledComponentNormSq ω u i

/-- For a finite dependent family with constant positive weight, its squared weighted L² norm
is the weight times its squared canonical L² norm. -/
theorem compositeWeightedL2Norm_const_sq
    (c : PosReal) (x : ∀ i, E i) :
    compositeWeightedL2Norm (fun _ : ι ↦ c) x ^ (2 : ℕ) =
      (c : ℝ) * ‖WithLp.toLp 2 x‖ ^ (2 : ℕ) := by
  have hsum : 0 ≤ ∑ i, (c : ℝ) * ‖x i‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg c.2.le (sq_nonneg ‖x i‖)
  rw [compositeWeightedL2Norm_def, Real.sq_sqrt hsum, ← Finset.mul_sum,
    PiLp.norm_sq_eq_of_L2]

/-- Half the squared weighted L² distance with reciprocal constant weight σ⁻¹ is the
squared canonical L² distance multiplied by 1 / (2 * σ). -/
theorem half_weighted_sqnorm_eq_initial_lyapunov
    (σ : PosReal) (y0 yStar : ∀ i, E i) :
    (1 / 2 : ℝ) *
        compositeWeightedL2Norm (fun _ : ι ↦ σ⁻¹) (y0 - yStar) ^ (2 : ℕ) =
      (1 / (2 * (σ : ℝ))) * ‖WithLp.toLp 2 (y0 - yStar)‖ ^ (2 : ℕ) := by
  rw [compositeWeightedL2Norm_const_sq, PosReal.coe_inv]
  have hσ : (σ : ℝ) ≠ 0 := ne_of_gt σ.2
  field_simp [hσ]

/-- The weighted L² norm of the inverse rescaling of a canonical L² vector equals its norm. -/
theorem compositeWeightedL2Norm_linearEquivToPiLp_symm_eq
    (ω : ι → Set.Ioi (0 : ℝ)) (x : PiLp (2 : ENNReal) E) :
    compositeWeightedL2Norm ω ((compositeWeightedL2LinearEquivToPiLp ω).symm x) = ‖x‖ := by
  simpa using
    norm_compositeWeightedL2LinearEquivToPiLp_eq ω
      ((compositeWeightedL2LinearEquivToPiLp ω).symm x) |>.symm

/-- For strictly positive weights, the weighted L² norm vanishes exactly on the zero family. -/
theorem compositeWeightedL2Norm_eq_zero_iff (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) :
    compositeWeightedL2Norm ω u = 0 ↔ u = 0 := by
  rw [← norm_compositeWeightedL2LinearEquivToPiLp_eq (ω := ω) (u := u), norm_eq_zero]
  exact (compositeWeightedL2LinearEquivToPiLp ω).map_eq_zero_iff

end

end

public section

/-- The `ℓ^∞` norm of a finite nonnegative antitone real vector is its
first coordinate. -/
lemma linfty_norm_eq_first_of_antitone_nonneg {k : ℕ} (hk : 0 < k) {f : Fin k → ℝ}
    (hf_mono : Antitone f) (hf_nonneg : ∀ i, 0 ≤ f i) :
    ‖toLp (⊤ : ENNReal) f‖ = f ⟨0, hk⟩ := by
  let i0 : Fin k := ⟨0, hk⟩
  -- Rewrite the `WithLp ∞` norm as the sup norm on the finite coordinate family.
  rw [PiLp.norm_toLp, Pi.norm_def]
  have hsup : Finset.univ.sup (fun i : Fin k ↦ ‖f i‖₊) = ‖f i0‖₊ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      -- Antitonicity shows every coordinate is bounded above by the first one.
      have hle : f i ≤ f i0 := hf_mono (show i0 ≤ i by exact Nat.zero_le i)
      rw [Real.nnnorm_of_nonneg (hf_nonneg i), Real.nnnorm_of_nonneg (hf_nonneg i0)]
      exact hle
    · -- The first coordinate itself appears in the finite supremum.
      simpa using
        (Finset.le_sup (s := Finset.univ) (f := fun i : Fin k ↦ ‖f i‖₊)
          (Finset.mem_univ i0) : ‖f i0‖₊ ≤ Finset.univ.sup (fun i : Fin k ↦ ‖f i‖₊))
  rw [hsup, Real.nnnorm_of_nonneg (hf_nonneg i0)]
  simp [i0]

end

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

universe uDup

section

variable {E : Type uDup}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The diagonal duplication operator sending `z` to the constant `p`-block vector
`(z, …, z)` in the `L²` block product `PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)`. -/
abbrev dual_block_duplication
    (E : Type uDup) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) : E →L[ℝ] PiLp (2 : ENNReal) (fun _ : Fin p ↦ E) :=
  ((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun _ : Fin p ↦ ContinuousLinearMap.id ℝ E)

/-- Every block coordinate of the duplicated vector `𝒜(z)` is equal to `z`. -/
@[simp] theorem dual_block_duplication_apply
    (p : ℕ) (z : E) (i : Fin p) :
    dual_block_duplication E p z i = z := by
  simp [dual_block_duplication]

/-- The duplicated `L²` block vector has squared norm `p * ‖z‖²`. -/
lemma dual_block_duplication_norm_sq_apply
    (p : ℕ) (z : E) :
    ‖dual_block_duplication E p z‖ ^ (2 : ℕ) = (p : ℝ) * ‖z‖ ^ (2 : ℕ) := by
  calc
    ‖dual_block_duplication E p z‖ ^ (2 : ℕ)
        = ∑ i : Fin p, ‖dual_block_duplication E p z i‖ ^ (2 : ℕ) := by
            simpa using
              (PiLp.norm_sq_eq_of_L2 (fun _ : Fin p ↦ E) (dual_block_duplication E p z))
    _ = ∑ i : Fin p, ‖z‖ ^ (2 : ℕ) := by
          simp
    _ = (p : ℝ) * ‖z‖ ^ (2 : ℕ) := by
          simp

/-- The duplication map scales every norm by `√p`. -/
lemma dual_block_duplication_norm_apply
    (p : ℕ) (z : E) :
    ‖dual_block_duplication E p z‖ = Real.sqrt (p : ℝ) * ‖z‖ := by
  have hp_nonneg : 0 ≤ (p : ℝ) := by
    exact_mod_cast Nat.zero_le p
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [dual_block_duplication_norm_sq_apply, mul_pow, Real.sq_sqrt hp_nonneg]

end

section

variable {E : Type uDup}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- The diagonal duplication operator on the `p`-fold `L²` block product has squared operator norm
`p`. -/
theorem dual_block_duplication_opNorm_sq
    (p : ℕ) :
    ‖dual_block_duplication E p‖ ^ (2 : ℕ) = (p : ℝ) := by
  have hp_nonneg : 0 ≤ (p : ℝ) := by
    exact_mod_cast Nat.zero_le p
  have hnorm :
      ‖dual_block_duplication E p‖ = Real.sqrt (p : ℝ) := by
    simpa using
      (ContinuousLinearMap.homothety_norm (dual_block_duplication E p)
        (dual_block_duplication_norm_apply (E := E) p))
  calc
    ‖dual_block_duplication E p‖ ^ (2 : ℕ) = (Real.sqrt (p : ℝ)) ^ (2 : ℕ) := by
      rw [hnorm]
    _ = (p : ℝ) := by
      exact Real.sq_sqrt hp_nonneg

end

end

end
