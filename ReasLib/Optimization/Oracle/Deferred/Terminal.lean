/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two different continuations of the last exact scalar reply
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

namespace Shape

/-- To the right of t we can expose the line through d and then add
one of two more lines. The last two inequalities cover the transition
to the middle, where one can reply with the constant value 1. -/
def Wing (s : Shape) (u d t : ℝ) : Prop :=
  s.b ≤ u ∧ -s.L ≤ d ∧ d ≤ s.R ∧ -d ≤ s.h * s.b ∧ d ≤ s.h * s.a ∧
  s.L ≤ s.h * u ∧ s.a + u ≤ d + s.L ∧ d ≤ t ∧
  s.b * (t+s.L) ≤ u * (t-d) ∧ s.a ≤ s.R-t ∧ s.R ≤ s.h * (s.R-t)

variable {s : Shape} {u d t x : ℝ}

private lemma right_cap (h : s.Good) (ht : s.Wing u d t) (hx : t ≤ x) :
    ∀ y, Foil s.env x ((x-d)/s.b) y := by
  intro y
  obtain ⟨hu,hL,hR,hb,ha,hU,hd,htd,hr,_,_⟩ := ht
  have hup := h.pb.trans_le hu
  have hl := increasing h le_rfl (z := d) ⟨hL,hR⟩ hb
  have hfix : Line.atPoint ⟨1/s.b,d⟩ x = (x-d)/s.b := by unfold Line.atPoint; ring
  rcases le_total y (d-s.a) with hy|hy
  · have hn := decreasing h le_rfl (z := d) ⟨hL,hR⟩ ha
    refine ⟨_, _, hl, hn, hfix, ?_, ?_, le_max_of_le_right ?_⟩
    · change -1/s.a * (x-d) ≤ (x-d)/s.b
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (by norm_num) h.pa.le) (by linarith)) (div_nonneg (by linarith) h.pb.le)
    · simp [Line.atPoint]
    · change 1 ≤ -1/s.a * (y-d)
      rw [show -1/s.a * (y-d) = (d-y)/s.a by ring, le_div_iff₀ h.pa]
      linarith
  · have hn := increasing h hu (z := -s.L) ⟨le_rfl, hL.trans hR⟩ (by simpa using hU)
    refine ⟨_, _, hl, hn, hfix, ?_, ?_, le_max_of_le_right ?_⟩
    · change 1/u * (x - -s.L) ≤ (x-d)/s.b
      rw [show 1/u * (x - -s.L) = (x+s.L)/u by ring, div_le_div_iff₀ hup h.pb]
      nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)]
    · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one h.pb.le)
        (show -s.L - d ≤ 0 by linarith)
    · change 1 ≤ 1/u * (y - -s.L)
      rw [show 1/u * (y - -s.L) = (y+s.L)/u by ring, le_div_iff₀ hup]
      linarith

private lemma middle (h : s.Good) {u' d' t' : ℝ}
    (ht : s.Wing u d t) (ht' : s.swap.Wing u' d' t')
    (hx : x ≤ t) (hx' : -x ≤ t') : ∀ y, Foil s.env x 1 y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,ha'⟩ := ht
  obtain ⟨_,_,_,_,_,_,_,_,_,hb,hb'⟩ := ht'
  simp only [swap] at hb hb'
  have hL : s.b ≤ x+s.L := by linarith
  have hR : s.a ≤ s.R-x := by linarith
  have hp := h.pb.trans_le hL
  have hq := h.pa.trans_le hR
  have hlen : -s.L ≤ s.R := by linarith [h.l0,h.r0]
  intro y
  rcases le_total x y with hy|hy
  · have hl := increasing h hL (z := -s.L) ⟨le_rfl,hlen⟩ (by
      linarith [mul_le_mul_of_nonneg_left (show s.L-t' ≤ x+s.L by linarith) h.h0])
    have he : Line.atPoint ⟨1/(x+s.L),-s.L⟩ x = 1 := by
      change 1/(x+s.L) * (x - -s.L) = 1
      rw [sub_neg_eq_add]; field_simp
    refine ⟨_, _, hl, hl, he, he.le, by simp [Line.atPoint], le_max_of_le_left ?_⟩
    refine he.ge.trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hy _) (by change 0 ≤ 1/(x+s.L); positivity)
  · have hl := decreasing h hR (z := s.R) ⟨hlen,le_rfl⟩
      (ha'.trans (mul_le_mul_of_nonneg_left (by linarith) h.h0))
    have he : Line.atPoint ⟨-1/(s.R-x),s.R⟩ x = 1 := by
      change -1/(s.R-x) * (x-s.R) = 1
      rw [show x-s.R = -(s.R-x) by ring]; field_simp
    refine ⟨_, _, hl, hl, he, he.le, by simp [Line.atPoint], le_max_of_le_left ?_⟩
    refine he.ge.trans ?_
    exact mul_le_mul_of_nonpos_left (sub_le_sub_right hy _)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) hq.le)

/-- The last query can occur before the choice of hard output. This
one-dimensional argument will be used after all other coordinates close. -/
theorem terminal (h : s.Good) {u' d' t' : ℝ}
    (ht : s.Wing u d t) (ht' : s.swap.Wing u' d' t') : s.Can 1 := by
  have h0 : (0:ℝ) ∈ s.env.flat := ⟨neg_nonpos.mpr h.l0,h.r0⟩
  have he : Last s.env := by
    intro x
    rcases le_total t x with hx|hx
    · exact ⟨_, right_cap h ht hx⟩
    rcases le_total t' (-x) with hx'|hx'
    · exact ⟨_, fun y => mirror (right_cap h.swap ht' hx' (-y))⟩
    · exact ⟨1, middle h ht ht' hx hx'⟩
  obtain ⟨w,hw,ha,hp⟩ := terminal_window s.env isCompact_Icc ⟨_,h0⟩ (nonneg h) he
  exact ⟨w,hw.subset,ha,hp⟩

end Shape

end ValueAdversary.Deferred
