/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two unequal slopes for exact value queries

The two legs of the upper envelope meet at `(c,h)`. Their respective
horizontal distances to zero are `a` and `b`. After a query to the right
we keep the old left slope and decrease only the right slope. The new
right leg still passes through `(c,h)`. This permits a factor five per
refinement and a factor two for the last one.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

structure Wedge where
  c : ℝ
  a : ℝ
  b : ℝ
  h : ℝ
  ha : 0 < a
  hb : 0 < b
  hh : 0 ≤ h

namespace Wedge

variable (w : Wedge)

def limited (M : ℝ) : Prop := w.h / w.a ≤ M ∧ w.h / w.b ≤ M

def cap (t : ℝ) : ℝ :=
  max (w.h + w.h / w.a * (w.c - t)) (w.h + w.h / w.b * (t - w.c))

theorem onRight {t : ℝ} (ht : w.c ≤ t) :
    w.cap t = w.h + w.h / w.b * (t - w.c) := by
  apply max_eq_right
  exact add_le_add le_rfl (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg w.hh w.ha.le) (sub_nonpos.mpr ht))
    (mul_nonneg (div_nonneg w.hh w.hb.le) (sub_nonneg.mpr ht)))

theorem lower (t : ℝ) : w.h ≤ w.cap t := by
  rcases le_total w.c t with ht | ht
  · rw [w.onRight ht]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg w.hh w.hb.le) (sub_nonneg.mpr ht))
  · exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg w.hh w.ha.le)
      (sub_nonneg.mpr ht))).trans (le_max_left _ _)

/-- At the last challenge only the two zeroes need to be available. -/
def reach : ℕ → ℝ → ℝ → ℝ
  | 0, _, b => b
  | _+1, a, b => a + 2 * b

def view (k : ℕ) : Envelope :=
  ⟨Set.Icc (w.c - reach k w.a w.b) (w.c + reach k w.b w.a), w.cap⟩

theorem center_mem (k : ℕ) : w.c ∈ (w.view k).flat := by
  cases k <;> simp only [view, reach, Set.mem_Icc] <;> constructor <;> linarith [w.ha, w.hb]

def swap : Wedge := ⟨-w.c, w.b, w.a, w.h, w.hb, w.ha, w.hh⟩

theorem swap_view (k : ℕ) : w.swap.view k = (w.view k).reflect := by
  unfold view Envelope.reflect
  congr 1
  · ext t
    simp only [swap, Set.mem_setOf_eq, Set.mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  · funext t
    simp only [cap, swap]
    rw [max_comm]
    congr 3 <;> ring

/-- A right cut vanishes at `c-b`. The new interval has right endpoint
`c-b` and the same left endpoint as the old interval. -/
def move : ℕ → Wedge
  | 0 =>
    ⟨w.c - (w.a/2 + w.b), w.a/2, w.a/2 + w.b, w.h/2,
      by linarith [w.ha], by linarith [w.ha,w.hb], by linarith [w.hh]⟩
  | _+1 =>
    ⟨w.c - 4 * ((2*w.a + 5*w.b)/15), w.a/5, (2*w.a + 5*w.b)/15, w.h/5,
      by linarith [w.ha], by linarith [w.ha,w.hb], by linarith [w.hh]⟩

theorem flat_move (k : ℕ) : ((w.move k).view k).flat =
    Set.Icc (w.c - (w.a + 2*w.b)) (w.c - w.b) := by
  cases k <;> simp only [view, move, reach] <;> congr 1 <;> ring

theorem move_left (k : ℕ) : (w.move k).h / (w.move k).a = w.h / w.a := by
  cases k <;> simp only [move] <;> ring

theorem move_right (k : ℕ) : (w.move k).h / (w.move k).b ≤ w.h / w.b := by
  rw [div_le_div_iff₀ (w.move k).hb w.hb]
  cases k <;> simp only [move] <;>
    linarith [mul_nonneg w.hh w.ha.le, mul_nonneg w.hh w.hb.le]

theorem move_anchor (k : ℕ) :
    (w.move k).h + (w.move k).h / (w.move k).b * (w.c - (w.move k).c) = w.h := by
  apply eq_sub_iff_add_eq'.mp
  rw [div_mul_eq_mul_div, div_eq_iff (w.move k).hb.ne']
  cases k <;> simp only [move] <;> ring

theorem move_cap (k : ℕ) (t : ℝ) : (w.move k).cap t ≤ w.cap t := by
  apply max_le
  · apply le_trans _ (le_max_left _ _)
    rw [w.move_left]
    exact add_le_add (by cases k <;> simp only [move] <;> linarith [w.hh])
      (mul_le_mul_of_nonneg_left
        (by cases k <;> simp only [move] <;> linarith [w.ha,w.hb])
        (div_nonneg w.hh w.ha.le))
  · rcases le_total t w.c with ht | ht
    · apply le_trans _ (w.lower t)
      conv_rhs => rw [← w.move_anchor k]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith)
        (div_nonneg (w.move k).hh (w.move k).hb.le))
    · rw [w.onRight ht]
      linarith only [w.move_anchor k,
        mul_le_mul_of_nonneg_right (w.move_right k) (sub_nonneg.mpr ht)]

/-- The initial height needed to keep the final challenge worth `p`. -/
def reserve (p : ℝ) : ℕ → ℝ
  | 0 => p
  | k+1 => 2 * 5^k * p

theorem reserve_le {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : p ≤ reserve p k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [reserve]
    exact le_mul_of_one_le_left hp (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := k)])

theorem right_reply {M x : ℝ} (hM : w.limited M) (hx : w.c ≤ x) (k : ℕ) (u : Envelope)
    (hs : u.flat ⊆ (w.view k).flat) (hr : ∀ t ∈ u.flat, t ≤ w.c - w.b)
    (hcap : ∀ t, u.cap t ≤ w.cap t) :
    (w.view k).Reply M x u (w.h / w.b) (w.h - w.h / w.b * w.c) where
  slope := by rw [abs_of_nonneg (div_nonneg w.hh w.hb.le)]; exact hM.2
  touches := by change _ = w.cap x; rw [w.onRight hx]; ring
  under t := by
    apply le_trans _ (le_max_right _ _)
    exact le_of_eq (by ring)
  smaller := hs
  low t ht := by
    linarith only [mul_le_mul_of_nonneg_left (hr t ht) (div_nonneg w.hh w.hb.le),
      div_mul_cancel₀ w.h w.hb.ne']
  decreases := hcap

private theorem both_sides {M p : ℝ} {k : ℕ}
    (reply : ∀ v : Wedge, v.limited M → reserve p k ≤ v.h →
      ∀ x, v.c ≤ x → ∃ u a b, (v.view k).Reply M x u a b ∧ Envelope.Ready M p k u)
    (hp : 0 ≤ p) (hM : w.limited M) (hh : reserve p k ≤ w.h) :
    Envelope.Ready M p (k+1) (w.view k) := by
  refine ⟨⟨_, w.center_mem k⟩,
    fun t => (reserve_le hp k).trans (hh.trans (w.lower t)), fun x => ?_⟩
  rcases le_total w.c x with h | h
  · exact reply w hM hh x h
  · obtain ⟨u, a, b, h₁, h₂⟩ := reply w.swap ⟨hM.2,hM.1⟩ hh (-x) (neg_le_neg h)
    rw [w.swap_view] at h₁
    refine ⟨u.reflect, -a, b, ?_, h₂.reflect⟩
    simpa using h₁.reflect

/-- After `k` refinements an additional challenge at the proposed output is possible. -/
theorem ready {M p : ℝ} (hp : 0 ≤ p) (k : ℕ)
    (hM : w.limited M) (hh : reserve p k ≤ w.h) :
    Envelope.Ready M p (k+1) (w.view k) := by
  induction k generalizing w with
  | zero =>
    refine w.both_sides (fun v hMv _ x hx => ?_) hp hM hh
    let u : Envelope := ⟨{v.c - v.b}, fun _ => 0⟩
    refine ⟨u, _, _, v.right_reply hMv hx 0 u ?_ ?_ ?_,
      ⟨Set.singleton_nonempty _, fun _ => rfl⟩⟩
    · intro t ht
      rw [show t = v.c - v.b from ht]
      exact ⟨le_rfl, by simp only [reach]; linarith [v.ha, v.hb]⟩
    · exact fun t ht => (show t = v.c - v.b from ht).le
    · exact fun t => v.hh.trans (v.lower t)
  | succ k ih =>
    refine w.both_sides (fun v hMv hv x hx => ?_) hp hM hh
    have hl : (v.move k).limited M := ⟨(v.move_left k).le.trans hMv.1,
      (v.move_right k).trans hMv.2⟩
    have hnew : reserve p k ≤ (v.move k).h := by
      cases k <;> simp only [reserve, move, pow_succ] at hv ⊢ <;> linarith
    refine ⟨_, _, _, v.right_reply hMv hx (k+1) ((v.move k).view k) ?_ ?_
      (v.move_cap k), ih _ hl hnew⟩
    · rw [v.flat_move]
      exact Set.Icc_subset_Icc le_rfl (by simp only [reach]; linarith [v.ha, v.hb])
    · rw [v.flat_move]
      exact fun _ ht => ht.2

end Wedge

/-- Denominator for a box of radius `R`, initial slope limit `M` and `d` calls
followed by a challenge at the output. -/
def budget : ℕ → ℝ
  | 0 => 1
  | k+1 => 6 * 5^k

theorem budget_pos (d : ℕ) : 0 < budget d := by
  cases d <;> rw [budget] <;> positivity

theorem box_ready {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (d : ℕ) :
    ∃ w : Envelope, w.flat ⊆ Set.Icc (-R) R ∧
      Envelope.Ready M (M * R / budget d) (d+1) w := by
  have hp := div_pos (mul_pos hM hR) (budget_pos d)
  cases d with
  | zero =>
    let v : Wedge := ⟨0, R, R, M * R, hR, hR, (mul_pos hM hR).le⟩
    refine ⟨v.view 0, ?_, v.ready hp.le 0 ?_ ?_⟩
    · simp [v, Wedge.view, Wedge.reach]
    · simp [v, Wedge.limited, hR.ne']
    · simp [v, Wedge.reserve, budget]
  | succ k =>
    let v : Wedge := ⟨0, R/3, R/3, M * R/3, by positivity, by positivity, by positivity⟩
    refine ⟨v.view (k+1), ?_, v.ready hp.le (k+1) ?_ ?_⟩
    · apply Set.Icc_subset_Icc <;> simp only [v, Wedge.reach] <;> linarith
    · simp only [v, Wedge.limited]
      constructor <;> rw [div_le_iff₀ (by positivity)] <;> exact le_of_eq (by ring)
    · simp only [Wedge.reserve, budget, v]
      exact le_of_eq (by field_simp; ring)

end ValueAdversary
