/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Scalar.Script
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging a single interval change to one or two queries

A common answer at a middle query permits us to wait until the next
action is specified. If that action is on the right we retain a left
interval. Otherwise we reflect and retain a right interval.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Scalar

namespace Frame

variable {s t : Frame} {C : Frame → Prop} {c x y : ℝ}

/-- Permitted frames, with either orientation. -/
def Chosen (C : Frame → Prop) (s : Frame) : Prop :=
  C s ∨ ∃ t, C t ∧ s = t.flip

def Final (s : Frame) (x : ℝ) : Prop :=
  ∃ t d, Placement s t 1 d ∧ 1*t.b-d ≤ x ∧ 1 ≤ t.r*(x+d)

def Single (C : Frame → Prop) (c : ℝ) (s : Frame) (x : ℝ) : Prop :=
  ∃ t d, Chosen C t ∧ Placement s t c d ∧ c*t.b-d ≤ x

def Wait (C : Frame → Prop) (c : ℝ) (s : Frame) (x y : ℝ) : Prop :=
  ∃ t d, Chosen C t ∧ Placement s t (c^2) d ∧ c^2*t.b-d ≤ x ∧
    c ≤ c^2*(t.r*t.b) ∧ s.reply t d x = y

/-- At every query there is either a direct substitution or one common
value allowing both possible orientations of the delayed substitution. -/
def Covered (C : Frame → Prop) (c : ℝ) (s : Frame) : Prop :=
  (∀ x, Final s x ∨ Final s.flip (-s.r*x)) ∧
  (∀ x, Single C c s x ∨ Single C c s.flip (-s.r*x) ∨
    ∃ y, Wait C c s x y ∧ Wait C c s.flip (-s.r*x) y)

private theorem gap_last {v : ℝ} {p : ℝ → Script 0} (he : p y = .answer v)
    (hl : Wait C c s x y) (hr : Wait C c s.flip (-s.r*x) y) :
    s.Gap (.ask x p) (c^1) := by
  rcases le_total x v with h|h
  · obtain ⟨t,d,_,hd,hx,hb,rfl⟩ := hl
    exact hd.last hx h p he hb
  · obtain ⟨t,d,_,hd,hx,hb,rfl⟩ := hr
    apply of_mirror
    have hv := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr s.hr.le)
    apply hd.last hx hv (fun y => s.mirror (p y)) _ hb
    rw [he]
    rfl

private theorem gap_delayed {n : ℕ} {v : ℝ} {p : ℝ → Script (n+1)} {q : ℝ → Script n}
    (he : p y = .ask v q) (hl : Wait C c s x y) (hr : Wait C c s.flip (-s.r*x) y)
    (ih : ∀ t, Chosen C t → Hard t c n) :
    s.Gap (.ask x p) (c^(n+1+1)) := by
  rcases le_total x v with h|h
  · obtain ⟨t,d,hc,hd,hx,_,rfl⟩ := hl
    exact hd.delayed hx h p q he (ih _ hc)
  · obtain ⟨t,d,hc,hd,hx,_,rfl⟩ := hr
    apply of_mirror
    have hv := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr s.hr.le)
    apply hd.delayed hx hv (fun y => s.mirror (p y)) (fun y => s.mirror (q y)) _ (ih _ hc)
    rw [he]
    rfl

private theorem gap_wait {n : ℕ} (p : ℝ → Script n)
    (hl : Wait C c s x y) (hr : Wait C c s.flip (-s.r*x) y)
    (ih : ∀ j, j < n+1 → ∀ t, Chosen C t → Hard t c j) :
    s.Gap (.ask x p) (c^(n+1)) := by
  generalize he : p y = w
  cases w with
  | answer v => exact gap_last he hl hr
  | @ask j v q => exact gap_delayed he hl hr (ih j (by omega))

/-- The finite list of interval and reply checks in `Covered` suffices
for every adaptive tree, with no regularity or query-domain restriction. -/
theorem hard_of_covered (cover : ∀ s, C s → Covered C c s) (hs : C s) (n : ℕ) :
    s.Hard c n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have aux (j : ℕ) (hj : j < n) (t : Frame) (ht : Chosen C t) : Hard t c j := by
      rcases ht with h|⟨u,h,rfl⟩
      · exact ih j hj h
      · exact (ih j hj h).flip
    intro p
    cases p with
    | answer x =>
      rcases (cover _ hs).1 x with ⟨t,d,h,hx,hp⟩|⟨t,d,h,hx,hp⟩
      · exact h.terminal hx hp
      · exact of_mirror (h.terminal hx hp)
    | @ask j x p =>
      rcases (cover _ hs).2 x with ⟨t,d,ht,h,hx⟩|⟨t,d,ht,h,hx⟩|⟨y,hl,hr⟩
      · exact h.immediate hx p (aux j (by omega) t ht)
      · exact of_mirror (h.immediate hx (fun y => s.mirror (p y)) (aux j (by omega) t ht))
      · exact gap_wait p hl hr aux

end Frame

end ValueAdversary.Scalar
