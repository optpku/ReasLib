/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Seal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric intervals and bounds on their affine cuts
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

/-- Reciprocal slopes a, b, height h and available room L, R to the two
sides of the origin. The roots of the two bounding lines need not both
belong to the interval at the last stage. -/
structure Shape where
  a : ℝ
  b : ℝ
  h : ℝ
  L : ℝ
  R : ℝ

namespace Shape

def Good (s : Shape) : Prop :=
  1 ≤ s.a ∧ 1 ≤ s.b ∧ 0 ≤ s.h ∧ 0 ≤ s.L ∧ 0 ≤ s.R

def env (s : Shape) : Envelope :=
  ⟨Set.Icc (-s.L) s.R, fun x => max (s.h - x/s.a) (s.h + x/s.b)⟩

def swap (s : Shape) : Shape := ⟨s.b,s.a,s.h,s.R,s.L⟩

def Can (s : Shape) (k : ℕ) : Prop :=
  ∃ w : Envelope, w.flat ⊆ s.env.flat ∧ (∀ t, w.cap t ≤ s.env.cap t) ∧ Play k w

variable {s : Shape}

lemma Good.pa (h : s.Good) : 0 < s.a := lt_of_lt_of_le zero_lt_one h.1
lemma Good.pb (h : s.Good) : 0 < s.b := lt_of_lt_of_le zero_lt_one h.2.1
lemma Good.h0 (h : s.Good) : 0 ≤ s.h := h.2.2.1
lemma Good.l0 (h : s.Good) : 0 ≤ s.L := h.2.2.2.1
lemma Good.r0 (h : s.Good) : 0 ≤ s.R := h.2.2.2.2

lemma Good.swap (h : s.Good) : s.swap.Good :=
  ⟨h.2.1,h.1,h.h0,h.r0,h.l0⟩

lemma right (h : s.Good) {x : ℝ} (hx : 0 ≤ x) :
    s.env.cap x = s.h + x/s.b := by
  exact max_eq_right (le_trans (sub_le_self _ (div_nonneg hx h.pa.le))
    (le_add_of_nonneg_right (div_nonneg hx h.pb.le)))

lemma swap_env (s : Shape) : s.swap.env = pull s.env 0 (-1) := by
  unfold env pull
  simp only [swap]
  congr 1
  · ext t
    simp only [Set.mem_Icc, Set.mem_setOf_eq]
    constructor <;> intro h <;> constructor <;> linarith
  · ext t
    rw [neg_one_mul, zero_add, neg_div, neg_div, sub_neg_eq_add, ← sub_eq_add_neg, max_comm]

lemma nonneg (h : s.Good) (t : ℝ) : 0 ≤ s.env.cap t := by
  rcases le_total 0 t with ht|ht
  · rw [right h ht]
    exact add_nonneg h.h0 (div_nonneg ht h.pb.le)
  · exact le_max_of_le_left (sub_nonneg.mpr
      (le_trans (div_nonpos_of_nonpos_of_nonneg ht h.pa.le) h.h0))

lemma under {l : Line} (hm : -1/s.a ≤ l.m ∧ l.m ≤ 1/s.b)
    (hc : l.atPoint 0 ≤ s.h) (t : ℝ) : l.atPoint t ≤ s.env.cap t := by
  unfold Line.atPoint at hc ⊢
  rcases le_total 0 t with ht | ht
  · apply le_max_of_le_right
    rw [show t/s.b = (1/s.b)*t by ring]
    linarith only [hc, mul_le_mul_of_nonneg_right hm.2 ht]
  · apply le_max_of_le_left
    rw [show t/s.a = -((-1/s.a)*t) by ring]
    linarith only [hc, mul_le_mul_of_nonpos_right hm.1 ht]

lemma increasing (h : s.Good) {u z : ℝ} (hu : s.b ≤ u)
    (hz : z ∈ s.env.flat) (hh : -z ≤ s.h * u) :
    Fits s.env ⟨1/u,z⟩ := by
  have hp := h.pb.trans_le hu
  have hm := one_div_le_one_div_of_le h.pb hu
  refine ⟨?_, hz, under ⟨?_,hm⟩ ?_⟩
  · change |1/u| ≤ 1
    rw [abs_of_pos (by positivity), div_le_iff₀ hp, one_mul]
    exact h.2.1.trans hu
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) h.pa.le) (by
      change 0 ≤ 1/u; positivity)
  · change 1/u * (0-z) ≤ s.h
    rw [show 1/u * (0-z) = -z/u by ring, div_le_iff₀ hp]
    exact hh

lemma decreasing (h : s.Good) {u z : ℝ} (hu : s.a ≤ u)
    (hz : z ∈ s.env.flat) (hh : z ≤ s.h * u) :
    Fits s.env ⟨-1/u,z⟩ := by
  have hp := h.pa.trans_le hu
  have hm := one_div_le_one_div_of_le h.pa hu
  refine ⟨?_, hz, under ⟨?_,?_⟩ ?_⟩
  · change |-1/u| ≤ 1
    rw [neg_div, abs_neg, abs_of_pos (by positivity), div_le_iff₀ hp, one_mul]
    exact h.1.trans hu
  · change -1/s.a ≤ -1/u
    rw [neg_div, neg_div]
    exact neg_le_neg hm
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
      (div_nonneg zero_le_one h.pb.le)
  · change -1/u * (0-z) ≤ s.h
    rw [show -1/u * (0-z) = z/u by ring, div_le_iff₀ hp]
    exact hh

lemma Can.swap {k : ℕ} (h : s.Can k) : s.swap.Can k := by
  obtain ⟨w,hw,ha,hp⟩ := h
  refine ⟨pull w 0 (-1), ?_, ?_, hp.pull (by norm_num) _⟩
  · rw [swap_env]; exact fun _ hx => hw hx
  · rw [swap_env]; exact fun t => ha _

lemma mirror {x v y : ℝ} (h : Foil s.swap.env (-x) v (-y)) : Foil s.env x v y := by
  obtain ⟨l,r,hl,hr,hx,hx',hz,hp⟩ := h
  have he : (-1:ℝ)^2 = 1 := by norm_num
  have hu : pull s.swap.env 0 (-1) = s.env := by rw [← swap_env]; rfl
  have hl' : Fits s.env (l.pull 0 (-1)) := hu ▸ hl.pull he 0
  have hr' : Fits s.env (r.pull 0 (-1)) := hu ▸ hr.pull he 0
  refine ⟨_, _, hl', hr', ?_, ?_, ?_, ?_⟩
  · rwa [pull_value he, neg_one_mul, zero_add]
  · rwa [pull_value he, neg_one_mul, zero_add]
  · rw [pull_value he]
    change l.atPoint (0 + -1 * (-1 * (r.z-0))) ≤ 0
    rwa [pull_root he]
  · rwa [pull_value he, pull_value he, neg_one_mul, zero_add]

end Shape

end ValueAdversary.Deferred
