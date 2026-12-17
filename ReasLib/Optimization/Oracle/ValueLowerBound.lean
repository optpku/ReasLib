/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.CoordinateMax
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A logarithmic lower bound with exact function values

An arbitrary information state may record the entire ordered history.
Each query exposes one coordinate cut. After the last query we can still
choose a cut at the proposed answer on a least-used coordinate.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

variable {ι : Type*} [Fintype ι] [Nonempty ι] {R M : ℝ} {S : Type*}

local notation "V" => EuclideanSpace ℝ ι

/-- An execution history may be compressed or kept in full. -/
structure Protocol (ι : Type*) (S : Type*) where
  initial : S
  query : S → EuclideanSpace ℝ ι
  advance : S → ℝ → S
  output : S → EuclideanSpace ℝ ι

namespace Protocol

variable (p : Protocol ι S)

def run (f : V → ℝ) : ℕ → S
  | 0 => p.initial
  | n+1 =>
    let a := run f n
    p.advance a (f (p.query a))

/-- Every oracle keeping the fixed values generates the very same history. -/
theorem history (b : Plan) (hr : 0 ≤ R) (hm : 0 ≤ M) (T : ℕ) :
    ∃ (s : Stage b ι R M) (a : S), (∑ i, s.count i) = T ∧
      ∀ g : V → ℝ, (∀ x, s.Fixed x → g x = s.f x) → p.run g T = a := by
  classical
  induction T with
  | zero => exact ⟨Stage.start ι hr hm, p.initial, by simp [Stage.start], fun _ _ => rfl⟩
  | succ T ih =>
    obtain ⟨s, a, hc, ha⟩ := ih
    let x := p.query a
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => (s.w j).cap (x j)) Finset.univ_nonempty
    let t := s.add x i
    refine ⟨t, p.advance a (t.f x), by rw [s.cost, hc], ?_⟩
    intro g hg
    have hg' : p.run g T = a := by
      refine ha g (fun y hy => ?_)
      obtain ⟨hf, he⟩ := s.preserves hy x i
      exact (hg y hf).trans he
    have hx : g x = t.f x := hg x (s.exposed x i (fun j => hi j (Finset.mem_univ _)))
    rw [run, hg']
    exact congrArg (p.advance a) hx

/-- The lower bound holds for a globally convex objective, with a minimizer
in the required box, even if queries away from the box are allowed. -/
theorem hard_instance (b : Plan) (hr : 0 ≤ R) (hm : 0 ≤ M) (T : ℕ) :
    ∃ (f : V → ℝ) (x : V) (d : ℕ),
      Fintype.card ι * d ≤ T ∧ ConvexOn ℝ Set.univ f ∧ Controlled f M ∧
      (∀ y, 0 ≤ f y) ∧ (∀ i, |x i| ≤ R) ∧ f x = 0 ∧
      b.a d * (M * R * b.weight d) ≤ f (p.output (p.run f T)) := by
  classical
  obtain ⟨s, a, hc, ha⟩ := p.history b hr hm T
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ s.count Finset.univ_nonempty
  have hmin : Fintype.card ι * s.count i ≤ T := by
    have h := Finset.sum_le_sum hi
    simpa [hc] using h
  let y := p.output a
  let t := s.add y i
  have he : p.run t.f T = a := ha _ (fun z hz => (s.preserves hz y i).2)
  obtain ⟨x, hx, hzero⟩ := t.minimizer
  refine ⟨t.f, x, s.count i, hmin, t.convex, t.lip, t.nonneg, hx, hzero, ?_⟩
  rw [he]
  exact s.price y i

end Protocol

/-- A constant fraction, suitable for all accuracies. -/
def stationary : Plan where
  a _ := 3 / 7
  lo _ := by norm_num
  hi _ := by norm_num
  compatible _ := by norm_num

theorem stationary_weight (d : ℕ) :
    stationary.weight d = 1 / (7 : ℝ) ^ d := by
  induction d with
  | zero => simp [Plan.weight]
  | succ d ih =>
    rw [Plan.weight, ih, pow_succ]
    simp only [stationary]
    ring

/-- Spend the entire remaining interval at the third cut. This gives
stronger integer bounds for fewer than three queries per coordinate. -/
def shortPlan : Plan where
  a k := match k with
    | 0 => 3 / 7
    | 1 => 1 / 2
    | _+2 => 1
  lo k := by rcases k with _ | _ | k <;> norm_num
  hi k := by rcases k with _ | _ | k <;> norm_num
  compatible k := by rcases k with _ | _ | k <;> norm_num

/-- Convert the integer estimate to a natural-logarithm lower bound. -/
theorem log_bound {ε : ℝ} {n d T : ℕ} (hr : 0 < R) (hm : 0 < M) (hε : 0 < ε)
    (hd : n * d ≤ T) (hp : 3 / 7 * (M * R / 7 ^ d) ≤ ε) :
    (n : ℝ) * Real.log (3 * M * R / (7 * ε)) ≤ T * Real.log 7 := by
  have hb : 3 * M * R / (7 * ε) ≤ (7 : ℝ) ^ d := by
    field_simp at hp ⊢
    linarith only [hp]
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hlog
  have hd' : (n : ℝ) * d ≤ T := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd' (Real.log_nonneg (by norm_num))

/-- With the short schedule, recover the unit coefficient on the logarithm
up to three calls per coordinate, retaining the original factor eight. -/
theorem short_bound {ε : ℝ} {n d T : ℕ} (hr : 0 < R) (hm : 0 < M) (hε : 0 < ε)
    (hd : n * d ≤ T) (hp : shortPlan.a d * (M * R * shortPlan.weight d) ≤ ε) :
    (n : ℝ) * min 3 (Real.log (M * R / (8 * ε))) ≤ T := by
  have hd' : (n : ℝ) * d ≤ T := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)).trans hd'
  by_cases h : 3 ≤ d
  · exact min_le_of_left_le (by exact_mod_cast h)
  apply min_le_of_right_le
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he' : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  interval_cases d
  · norm_num [Plan.weight, shortPlan] at hp ⊢
    linarith
  · norm_num [Plan.weight, shortPlan] at hp ⊢
    linarith [mul_le_mul_of_nonneg_right he.le hε.le]
  · norm_num [Plan.weight, shortPlan] at hp ⊢
    linarith [mul_le_mul_of_nonneg_right he'.le hε.le]

end ValueAdversary
