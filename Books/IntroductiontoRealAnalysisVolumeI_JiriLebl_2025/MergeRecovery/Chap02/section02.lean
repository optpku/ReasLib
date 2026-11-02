import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section02
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.MergeRecovery.Chap02.section01
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.SpecificLimits.NewtonSqrt
import ReasLib.Analysis.SpecificLimits.QuadraticRecursion
import ReasLib.MergeRecovery.PrivateAccess

section Chap02
section Section02

/- Lemma 2.2.1 (Squeeze lemma): If real sequences `a`, `x`, `b` satisfy
`a n ≤ x n ≤ b n` for every `n`, and both `a` and `b` converge to the same
limit `l`, then `x` also converges to `l`, so
`lim_{n → ∞} x_n = lim_{n → ∞} a_n = lim_{n → ∞} b_n`. -/
lemma inv_mul_sqrt_bounds :
    ∀ n : ℕ,
      0 ≤ (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ∧
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ≤ (1 : ℝ) / (n + 1) := by
  intro n
  have hpos_nat : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hden_pos :
      0 < (n + 1 : ℝ) * Real.sqrt (n + 1) :=
    mul_pos hpos_nat (Real.sqrt_pos.mpr hpos_nat)
  have h_nonneg :
      0 ≤ (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) :=
    le_of_lt (one_div_pos.mpr hden_pos)
  have h_one_le_nat : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have h_one_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast h_one_le_nat
  have h_sqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n + 1) := by
    have hmono : Real.sqrt (1 : ℝ) ≤ Real.sqrt (n + 1) :=
      Real.sqrt_le_sqrt h_one_le
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (n + 1) := hmono
  have hle : (n + 1 : ℝ) ≤ (n + 1 : ℝ) * Real.sqrt (n + 1) := by
    nlinarith
  have h_upper :
      (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ≤ (1 : ℝ) / (n + 1) :=
    one_div_le_one_div_of_le hpos_nat hle
  exact ⟨h_nonneg, h_upper⟩

lemma inv_mul_sqrt_converges_to_zero :
    ConvergesTo
      (fun n : ℕ =>
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1))) 0 := by
  refine
    squeeze_converges
      (a := fun _ : ℕ => (0 : ℝ))
      (b := fun n : ℕ => (1 : ℝ) / (n + 1))
      (x :=
        fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1))) (l := 0)
      ?hax ?hxb ?ha ?hb
  · intro n
    exact (inv_mul_sqrt_bounds n).1
  · intro n
    exact (inv_mul_sqrt_bounds n).2
  · simpa using (constant_seq_converges (0 : ℝ))
  · simpa using inv_nat_converges_to_zero

/- Lemma 2.2.3: If convergent real sequences `x` and `y` satisfy
`x n ≤ y n` for every `n`, then their limits obey
`lim_{n → ∞} x_n ≤ lim_{n → ∞} y_n`. -/
lemma limit_nonneg_of_pointwise_nonneg {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) : 0 ≤ l := by
  have h :=
    limit_le_of_pointwise_le
      (x := fun _ : ℕ => (0 : ℝ))
      (y := x)
      (l := 0)
      (m := l)
      (constant_seq_converges (0 : ℝ))
      hx
      (by
        intro n
        simpa using h_nonneg n)
  simpa using h

/- A pointwise lower bound for a convergent sequence bounds its limit below. -/
lemma limit_lower_bound_of_pointwise {x : RealSequence} {a l : ℝ}
    (hx : ConvergesTo x l) (hax : ∀ n : ℕ, a ≤ x n) : a ≤ l := by
  have h :=
    limit_le_of_pointwise_le
      (x := fun _ : ℕ => a)
      (y := x)
      (l := a)
      (m := l)
      (constant_seq_converges a)
      hx
      (by
        intro n
        simpa using hax n)
  simpa using h

/- A pointwise upper bound for a convergent sequence bounds its limit above. -/
lemma limit_upper_bound_of_pointwise {x : RealSequence} {b l : ℝ}
    (hx : ConvergesTo x l) (hxb : ∀ n : ℕ, x n ≤ b) : l ≤ b := by
  have h :=
    limit_le_of_pointwise_le
      (x := x)
      (y := fun _ : ℕ => b)
      (l := l)
      (m := b)
      hx
      (constant_seq_converges b)
      (by
        intro n
        simpa using hxb n)
  simpa using h

/- Corollary 2.2.4: (i) If a convergent real sequence has nonnegative terms,
then its limit is nonnegative. (ii) If a convergent real sequence is bounded
between real numbers `a` and `b`, then its limit also lies between `a` and
`b`. -/
lemma limit_abs_of_convergent {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) :
    ConvergesTo (fun n : ℕ => |x n|) |l| := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hineq : abs (abs (x n) - abs l) ≤ abs (x n - l) :=
    abs_abs_sub_abs_le_abs_sub (x n) l
  exact lt_of_le_of_lt hineq (hN n hn)

/- The absolute value of a convergent real sequence is also convergent. -/
lemma sqrtTwoNewtonSequence_monotone :
    MonotoneDecreasingSequence sqrtTwoNewtonSequence := by
  intro n
  have hpos : 0 < sqrtTwoNewtonSequence n := sqrtTwoNewtonSequence_pos n
  have hnonneg :
      0 ≤ (sqrtTwoNewtonSequence n) ^ 2 - 2 :=
    sqrtTwoNewtonSequence_sq_sub_two_nonneg n
  have hrec :
      sqrtTwoNewtonSequence (n + 1) =
        sqrtTwoNewtonSequence n -
          ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
            (2 * sqrtTwoNewtonSequence n) := by
    simp [sqrtTwoNewtonSequence]
  have hden_pos : 0 < 2 * sqrtTwoNewtonSequence n := by nlinarith
  have hfrac_nonneg :
      0 ≤
        ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
          (2 * sqrtTwoNewtonSequence n) :=
    div_nonneg hnonneg hden_pos.le
  have hle :
      sqrtTwoNewtonSequence (n + 1) ≤ sqrtTwoNewtonSequence n := by
    have := hrec
    linarith
  simpa [Nat.add_comm] using hle

/- The Newton sequence for `√2` converges to `√2`. -/
lemma sqrtTwoNewtonSequence_tendsto :
    ConvergesTo sqrtTwoNewtonSequence (Real.sqrt 2) := by
  classical
  have hmono : MonotoneDecreasingSequence sqrtTwoNewtonSequence :=
    sqrtTwoNewtonSequence_monotone
  have hnonneg : ∀ n, 0 ≤ sqrtTwoNewtonSequence n :=
    fun n => (sqrtTwoNewtonSequence_pos n).le
  have hanti :
      Antitone sqrtTwoNewtonSequence :=
    (monotoneDecreasingSequence_iff_antitone
        sqrtTwoNewtonSequence).1 hmono
  have hbound : BoundedSequence sqrtTwoNewtonSequence := by
    refine ⟨2, ?_⟩
    intro n
    have hle :
        sqrtTwoNewtonSequence n ≤ sqrtTwoNewtonSequence 0 :=
      hanti (Nat.zero_le n)
    have hzero : sqrtTwoNewtonSequence 0 = 2 := by
      simp [sqrtTwoNewtonSequence]
    have hle' : sqrtTwoNewtonSequence n ≤ 2 := by simpa [hzero] using hle
    have hpos' : |sqrtTwoNewtonSequence n| = sqrtTwoNewtonSequence n :=
      abs_of_nonneg (hnonneg n)
    simpa [hpos'] using hle'
  have hmono_seq : MonotoneSequence sqrtTwoNewtonSequence :=
    Or.inr hmono
  have hconv_seq : ConvergentSequence sqrtTwoNewtonSequence :=
    (monotone_sequence_bounded_iff_convergent
        (x := sqrtTwoNewtonSequence) hmono_seq).1 hbound
  rcases hconv_seq with ⟨l, hl⟩
  have htail :
      ConvergesTo (fun n => sqrtTwoNewtonSequence (n + 1)) l := by
    simpa [source0_sequenceTail] using!
      (source0_convergesTo_tail_of_converges (x := sqrtTwoNewtonSequence) (K := 0) hl)
  have hmul :
      ConvergesTo
        (fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (l * l) :=
    limit_mul_of_convergent hl htail
  have hconst2 : ConvergesTo (fun _ : ℕ => (2 : ℝ)) 2 :=
    constant_seq_converges 2
  have hmul2 :
      ConvergesTo
        (fun n =>
          2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (2 * (l * l)) := by
    have :=
      limit_mul_of_convergent (x := fun _ : ℕ => (2 : ℝ))
        (y := fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (l := 2) (m := l * l) hconst2 hmul
    simpa [mul_left_comm, mul_comm, mul_assoc] using this
  have hsq_conv :
      ConvergesTo
        (fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n)
        (l * l) :=
    limit_mul_of_convergent hl hl
  have hsq_add :
      ConvergesTo
        (fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n + 2)
        (l * l + 2) :=
    limit_add_of_convergent hsq_conv hconst2
  have hrec :
      ∀ n : ℕ,
        2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1) =
          (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
    intro n
    have hne : (2 * sqrtTwoNewtonSequence n) ≠ 0 := by
      have hpos := sqrtTwoNewtonSequence_pos n
      nlinarith
    have hrec' :
        sqrtTwoNewtonSequence (n + 1) =
          sqrtTwoNewtonSequence n -
            ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
              (2 * sqrtTwoNewtonSequence n) := by
      simp [sqrtTwoNewtonSequence]
    calc
      2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1)
          = 2 * sqrtTwoNewtonSequence n *
              (sqrtTwoNewtonSequence n -
                ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n)) := by
                simp [hrec']
      _ = (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
        have hxne : sqrtTwoNewtonSequence n ≠ 0 := by
          intro hx
          apply hne
          nlinarith [hx]
        have hmul_div :
            2 * sqrtTwoNewtonSequence n *
                (((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n)) =
              (sqrtTwoNewtonSequence n) ^ 2 - 2 := by
          field_simp [hxne]
        have hcalc :
            2 * sqrtTwoNewtonSequence n *
                (sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                    (2 * sqrtTwoNewtonSequence n)) =
              (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
          calc
            2 * sqrtTwoNewtonSequence n *
                (sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                    (2 * sqrtTwoNewtonSequence n)) =
                2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n -
                  2 * sqrtTwoNewtonSequence n *
                    (((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                      (2 * sqrtTwoNewtonSequence n)) := by ring
            _ =
                2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) := by
                simpa using hmul_div
            _ = (sqrtTwoNewtonSequence n) ^ 2 + 2 := by ring
        simpa using hcalc
  have hsq_add' :
      ConvergesTo
        (fun n => (sqrtTwoNewtonSequence n) ^ 2 + 2)
        (l * l + 2) := by
    simpa [pow_two] using hsq_add
  have hfun_eq :
      (fun n =>
        2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1)) =
        fun n => (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
    funext n
    simpa [pow_two] using hrec n
  have hright :
      ConvergesTo
        (fun n =>
          2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (l * l + 2) := by
    simpa [hfun_eq] using hsq_add'
  have hlimit_eq : 2 * (l * l) = l * l + 2 :=
    convergesTo_unique hmul2 hright
  have hsq : l ^ 2 = 2 := by
    have hsq' : l * l = 2 := by nlinarith
    simpa [pow_two] using hsq'
  have hl_nonneg : 0 ≤ l :=
    limit_le_of_pointwise_le (x := fun _ => (0 : ℝ))
      (y := sqrtTwoNewtonSequence) (l := 0) (m := l)
      (by simpa using (constant_seq_converges (0 : ℝ))) hl
      (by intro n; exact hnonneg n)
  have habs : |l| = Real.sqrt 2 := by
    have := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq_eq_abs] using this
  have hpos_abs : |l| = l := abs_of_nonneg hl_nonneg
  have hfinal : l = Real.sqrt 2 := by
    linarith
  simpa [hfinal] using hl

/- The Newton sequence for `√2` stays positive, decreases monotonically, and
converges to `√2`. -/
lemma quadraticRecursiveSequence_unbounded :
    ¬ BoundedSequence (quadraticRecursiveSequence 1) := by
  intro hB
  rcases hB with ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hlower := quadraticRecursiveSequence_one_lower_bound N
  have hnonneg : 0 ≤ quadraticRecursiveSequence 1 N := by linarith [hlower]
  have habsle : |quadraticRecursiveSequence 1 N| ≤ B := hB N
  have hle : quadraticRecursiveSequence 1 N ≤ B := by
    have hrewrite :
        |quadraticRecursiveSequence 1 N| =
          quadraticRecursiveSequence 1 N :=
      abs_of_nonneg hnonneg
    simpa [hrewrite] using habsle
  have hB_lt : (B : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : B < quadraticRecursiveSequence 1 N := by
    linarith [hlower, hB_lt]
  linarith

/- The quadratic recursion started at `1` does not converge. -/
lemma quadraticRecursiveSequence_diverges :
    ¬ ConvergentSequence (quadraticRecursiveSequence 1) := by
  intro hconv
  have hbounded : BoundedSequence (quadraticRecursiveSequence 1) :=
    convergentSequence_bounded hconv
  exact quadraticRecursiveSequence_unbounded hbounded

/- The quadratic recursion started at `0` is identically zero. -/
lemma quadraticRecursiveSequence_zero_converges :
    ConvergesTo (quadraticRecursiveSequence 0) 0 := by
  -- rewrite the recursion as the constant zero sequence and apply the constant limit
  have hconst : ConvergesTo (fun _ : ℕ => (0 : ℝ)) 0 :=
    constant_seq_converges (0 : ℝ)
  have hseq : quadraticRecursiveSequence 0 = fun _ : ℕ => (0 : ℝ) := by
    funext n
    exact quadraticRecursiveSequence_zero_eq_zero n
  exact hseq ▸ hconst

/- Proposition 2.2.10: If `x` is a real sequence and there exists `x₀ : ℝ`
and a convergent sequence `a` with `lim_{n → ∞} a_n = 0` such that
`|x_n - x₀| ≤ a_n` for every `n`, then `x` converges to `x₀`. -/
lemma ratio_test_for_sequences {x : RealSequence} {L : ℝ}
    (hx_ne : ∀ n : ℕ, x n ≠ 0)
    (hL : ConvergesTo (fun n : ℕ => |x (n + 1)| / |x n|) L) :
    (L < 1 → ConvergesTo x 0) ∧ (1 < L → ¬ BoundedSequence x) := by
  have hx_abs_pos : ∀ n : ℕ, 0 < |x n| := fun n => abs_pos.mpr (hx_ne n)
  have hL_nonneg : 0 ≤ L := by
    by_contra hneg
    have hpos : 0 < -L / 2 := by linarith
    rcases hL (-L / 2) hpos with ⟨N, hN⟩
    have h_nonneg : 0 ≤ |x (N + 1)| / |x N| := by
      have hden_pos : 0 < |x N| := hx_abs_pos N
      have hnum_nonneg : 0 ≤ |x (N + 1)| := abs_nonneg _
      exact div_nonneg hnum_nonneg hden_pos.le
    have hbound := hN N (le_rfl)
    have hlt : |x (N + 1)| / |x N| < L / 2 := by
      have hlt' := (abs_lt.mp hbound).2
      linarith
    have hpos' : 0 < L / 2 := lt_of_le_of_lt h_nonneg hlt
    linarith
  constructor
  · intro hLt
    -- choose `r` with `L < r < 1`
    set r : ℝ := (L + 1) / 2
    have hL_lt_r : L < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hLt, hrdef]
    have hr_lt_one : r < 1 := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hLt, hrdef]
    have hr_pos : 0 < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hL_nonneg, hrdef]
    -- eventual bound on the ratio by `r`
    rcases hL (r - L) (sub_pos.mpr hL_lt_r) with ⟨M, hM⟩
    have hratio_le : ∀ n ≥ M, |x (n + 1)| ≤ r * |x n| := by
      intro n hn
      have hbound := hM n hn
      have hlt : |x (n + 1)| / |x n| < r := by
        have hlt' := (abs_lt.mp hbound).2
        linarith
      have hden_pos : 0 < |x n| := hx_abs_pos n
      have hlt_mul : |x (n + 1)| < r * |x n| := by
        have hmul := (mul_lt_mul_of_pos_right hlt hden_pos)
        have hrewrite :
            |x (n + 1)| / |x n| * |x n| = |x (n + 1)| := by
          have hne : |x n| ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
        simpa [hrewrite, mul_comm, mul_left_comm, mul_assoc] using hmul
      exact le_of_lt hlt_mul
    -- compare the tail with a geometric sequence
    have hbound_tail :
        ∀ k : ℕ, |x (M + 1 + k)| ≤ |x (M + 1)| * r ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have hge : M ≤ M + 1 + k := by linarith
          have hstep := hratio_le (M + 1 + k) hge
          have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hmul_le :
              r * |x (M + 1 + k)| ≤ r * (|x (M + 1)| * r ^ k) :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          calc
            |x (M + 1 + k.succ)| = |x (M + 1 + k + 1)| := by
              simp [Nat.succ_eq_add_one, add_comm, add_left_comm]
            _ ≤ r * |x (M + 1 + k)| := by
              simpa [Nat.add_assoc] using hstep
            _ ≤ r * (|x (M + 1)| * r ^ k) := hmul_le
            _ = |x (M + 1)| * r ^ k * r := by ring_nf
            _ = |x (M + 1)| * r ^ k.succ := by
              simp [pow_succ, mul_comm, mul_left_comm]
    -- convergence of the geometric upper bound
    have hpow_conv :
        ConvergesTo (fun k : ℕ => r ^ k) 0 :=
      (pow_sequence_converges_or_unbounded (c := r) hr_pos).1 hr_lt_one
    have hconst := constant_seq_converges (|x (M + 1)|)
    have hupper :
        ConvergesTo (fun k : ℕ => |x (M + 1)| * r ^ k) 0 := by
      have hmul := limit_mul_of_convergent hconst hpow_conv
      simpa [mul_zero] using hmul
    -- squeeze the absolute values of the tail
    have htail_abs :
        ConvergesTo (fun k : ℕ => |x (M + 1 + k)|) 0 := by
      refine
        squeeze_converges (a := fun _ => 0)
          (b := fun k => |x (M + 1)| * r ^ k)
          (x := fun k => |x (M + 1 + k)|) (l := 0) ?_ ?_ ?_ ?_
      · intro k
        exact abs_nonneg _
      · intro k
        exact hbound_tail k
      · simpa using (constant_seq_converges (0 : ℝ))
      · simpa using hupper
    -- translate back to the original sequence
    have htail : ConvergesTo (source0_sequenceTail x M) 0 := by
      intro ε hε
      rcases htail_abs ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      have h := hN n hn
      have h' : |x (n + (M + 1))| < ε := by
        simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using h
      simpa [source0_sequenceTail, sub_eq_add_neg] using h'
    exact source0_convergesTo_of_tail_converges M htail
  · intro hgt
    -- choose `r` with `1 < r < L`
    set r : ℝ := (L + 1) / 2
    have hr_gt_one : 1 < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_lt_L : r < L := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    rcases hL (L - r) (sub_pos.mpr hr_lt_L) with ⟨M, hM⟩
    have hratio_ge : ∀ n ≥ M, |x (n + 1)| ≥ r * |x n| := by
      intro n hn
      have hbound := hM n hn
      have hgt_ratio : r < |x (n + 1)| / |x n| := by
        have hlt' := (abs_lt.mp hbound).1
        linarith
      have hden_pos : 0 < |x n| := hx_abs_pos n
      have hgt_mul : r * |x n| < |x (n + 1)| := by
        have hmul := (mul_lt_mul_of_pos_right hgt_ratio hden_pos)
        have hrewrite :
            |x (n + 1)| / |x n| * |x n| = |x (n + 1)| := by
          have hne : |x n| ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
        have hcomm :
            r * |x n| = |x n| * r := by ring
        -- reorder to match the `simpa` below
        have hmul' :
            |x n| * r < |x (n + 1)| := by
          have := hmul
          simpa [hrewrite, hcomm, mul_comm, mul_left_comm, mul_assoc] using this
        simpa [hcomm, mul_comm] using hmul'
      exact le_of_lt hgt_mul
    -- geometric lower bound on the tail
    have hbound_tail :
        ∀ k : ℕ, |x (M + 1 + k)| ≥ |x (M + 1)| * r ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have hge : M ≤ M + 1 + k := by linarith
          have hstep : r * |x (M + 1 + k)| ≤ |x (M + 1 + k.succ)| := by
            have h := hratio_ge (M + 1 + k) hge
            simpa [Nat.add_assoc] using h
          have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hmul :
              r * (|x (M + 1)| * r ^ k) ≤ r * |x (M + 1 + k)| :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          calc
            |x (M + 1)| * r ^ k.succ =
                r * (|x (M + 1)| * r ^ k) := by
                  simp [pow_succ, mul_comm, mul_left_comm]
            _ ≤ r * |x (M + 1 + k)| := hmul
            _ ≤ |x (M + 1 + k.succ)| := hstep
    -- derive a contradiction with the unbounded geometric sequence
    have hpow_unbounded :
        ¬ BoundedSequence (fun k : ℕ => r ^ k) :=
      (pow_sequence_converges_or_unbounded (c := r) hr_pos).2 hr_gt_one
    intro hbounded
    rcases hbounded with ⟨B, hB⟩
    have hpow_bounded : BoundedSequence (fun k : ℕ => r ^ k) := by
      refine ⟨B / |x (M + 1)|, ?_⟩
      intro k
      have h_upper : |x (M + 1 + k)| ≤ B := hB (M + 1 + k)
      have h_lower : |x (M + 1)| * r ^ k ≤ |x (M + 1 + k)| :=
        hbound_tail k
      have hCpos : 0 < |x (M + 1)| := hx_abs_pos (M + 1)
      have hcomp : |x (M + 1)| * r ^ k ≤ B := le_trans h_lower h_upper
      have hpow_le : r ^ k ≤ B / |x (M + 1)| := by
        have hmul : |x (M + 1)| * r ^ k ≤ B := hcomp
        have hmul' :
            |x (M + 1)| * r ^ k * (|x (M + 1)|)⁻¹ ≤ B * (|x (M + 1)|)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hCpos.le)
        have hne : |x (M + 1)| ≠ 0 := ne_of_gt hCpos
        have hleft :
            |x (M + 1)| * r ^ k * (|x (M + 1)|)⁻¹ = r ^ k := by
          field_simp [mul_comm, mul_left_comm, mul_assoc, hne]
        have hright :
            B * (|x (M + 1)|)⁻¹ = B / |x (M + 1)| := by
          simp [div_eq_mul_inv]
        have : r ^ k ≤ B / |x (M + 1)| := by
          simpa [hleft, hright, mul_comm, mul_left_comm, mul_assoc] using hmul'
        exact this
      have hpow_nonneg : 0 ≤ r ^ k := pow_nonneg (le_of_lt hr_pos) _
      have hpow_abs : |r ^ k| ≤ B / |x (M + 1)| := by
        have habs : |r ^ k| = r ^ k := abs_of_nonneg hpow_nonneg
        simpa [habs] using hpow_le
      simpa using hpow_abs
    exact hpow_unbounded hpow_bounded

/- Example 2.2.13: Applying the ratio test with
`|x_{n+1}| / |x_n| = 2 / (n + 1)`, we obtain
`lim_{n → ∞} (2^n / n!) = 0`. -/
lemma pow_two_over_factorial_nonzero :
    ∀ n : ℕ, (2 : ℝ) ^ n / (Nat.factorial n) ≠ 0 := by
  intro n
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  exact div_ne_zero hpow hfact

lemma pow_two_over_factorial_ratio_limit :
    ConvergesTo
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) 0 := by
  have hpos : ∀ n : ℕ, 0 < (2 : ℝ) ^ n / (Nat.factorial n) := by
    intro n
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hfact : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    exact div_pos hpow hfact
  have hratio :
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) =
        fun n : ℕ => (2 : ℝ) / (n + 1) := by
    funext n
    have hposn : 0 < (2 : ℝ) ^ n / (Nat.factorial n) := hpos n
    have hposn1 : 0 < (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      hpos (n + 1)
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    have hfact_succ_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have hsucc_ne : (n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hpos_abs :
        |(2 : ℝ) ^ n / (Nat.factorial n)| =
          (2 : ℝ) ^ n / (Nat.factorial n) := abs_of_pos hposn
    have hpos_abs1 :
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| =
          (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      abs_of_pos hposn1
    calc
      |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|
          =
            ((2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))) /
              ((2 : ℝ) ^ n / (Nat.factorial n)) := by
                simp [hpos_abs, hpos_abs1]
      _ = (2 : ℝ) / (n + 1) := by
        field_simp [pow_succ, Nat.factorial_succ, hpow_ne, hfact_ne,
          hfact_succ_ne, hsucc_ne]
        simp [Nat.factorial_succ]
        ring
  have hlim_inv : ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 :=
    inv_nat_converges_to_zero
  have hconst : ConvergesTo (fun _ : ℕ => (2 : ℝ)) 2 :=
    constant_seq_converges 2
  have hlim :
      ConvergesTo (fun n : ℕ => (2 : ℝ) / (n + 1)) 0 := by
    have hmul := limit_mul_of_convergent hconst hlim_inv
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  exact hratio ▸ hlim

lemma pow_two_over_factorial_converges_to_zero :
    ConvergesTo (fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n)) 0 := by
  have hx_ne := pow_two_over_factorial_nonzero
  have hratio := pow_two_over_factorial_ratio_limit
  have htest :=
      (ratio_test_for_sequences
          (x := fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n))
          (L := 0) hx_ne hratio).1
  have hconv := htest (by norm_num)
  simpa using hconv

/- Example 2.2.14: Using the ratio test on the sequence `(n / (1 + ε)^n)`,
for any `ε > 0` we get `n / (1 + ε)^n → 0`, which forces
`1 ≤ n^(1/n) < 1 + ε` for large `n`. Hence `lim_{n → ∞} n^(1/n) = 1`. -/
end Section02
end Chap02
