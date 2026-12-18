/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A final exact reply chosen before the last affine cut
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

/-- A line specified by its slope and a zero. -/
structure Line where
  m : ℝ
  z : ℝ

def Line.atPoint (l : Line) (x : ℝ) := l.m * (x - l.z)

structure Fits (w : Envelope) (l : Line) : Prop where
  slope : |l.m| ≤ 1
  root : l.z ∈ w.flat
  under : ∀ t, l.atPoint t ≤ w.cap t

/-- Given the query, reply, and proposed output, two lines can attain
the given reply, be simultaneously nonpositive at some surviving point,
and charge at least one at the output. -/
def Foil (w : Envelope) (x v y : ℝ) : Prop :=
  ∃ l r : Line, Fits w l ∧ Fits w r ∧
    l.atPoint x = v ∧ r.atPoint x ≤ v ∧
    l.atPoint r.z ≤ 0 ∧
    1 ≤ max (l.atPoint y) (r.atPoint y)

/-- One query of the unknown coordinate can still be answered, after
which *every* output can be challenged without changing that answer. -/
def Last (w : Envelope) : Prop :=
  ∀ x, ∃ v, ∀ y, Foil w x v y

/-- Every active window has a nonnegative cap. With one unit remaining
we may either expose an ordinary cut, or keep the final answer ambiguous. -/
def Play : ℕ → Envelope → Prop
  | 0, w => w.flat.Nonempty ∧ ∀ t, w.cap t = 0
  | k+1, w => w.flat.Nonempty ∧ (∀ t, 0 ≤ w.cap t) ∧ (k = 0 → Last w) ∧
      ∀ x, ∃ l : Line, ∃ u : Envelope, Fits w l ∧ l.atPoint x = w.cap x ∧
        u.flat ⊆ w.flat ∧ (∀ t ∈ u.flat, l.atPoint t ≤ 0) ∧
        (∀ t, u.cap t ≤ w.cap t) ∧ Play k u

lemma Play.inhabited {k : ℕ} {w : Envelope} (h : Play k w) : w.flat.Nonempty := by
  cases k <;> exact h.1

/-- Transport a window by the inverse image under t ↦ d + e t, e = ±1. -/
def pull (w : Envelope) (d e : ℝ) : Envelope :=
  ⟨{t | d + e*t ∈ w.flat}, fun t => w.cap (d+e*t)⟩

def Line.pull (l : Line) (d e : ℝ) : Line := ⟨e*l.m, e*(l.z-d)⟩

variable {e : ℝ}

lemma pull_root (he : e^2 = 1) (d z : ℝ) : d + e * (e * (z-d)) = z := by
  rw [← mul_assoc, ← sq, he]; ring

lemma pull_value (he : e^2 = 1) (d : ℝ) (l : Line) (t : ℝ) :
    (l.pull d e).atPoint t = l.atPoint (d+e*t) := by
  simp only [Line.pull, Line.atPoint]
  calc
    _ = l.m * (e*t - e^2*(l.z-d)) := by ring
    _ = _ := by rw [he]; ring

lemma Fits.pull {w : Envelope} {l : Line} (h : Fits w l) (he : e^2 = 1) (d : ℝ) :
    Fits (Deferred.pull w d e) (l.pull d e) := by
  refine ⟨?_, ?_, fun t => (pull_value he d l t).le.trans (h.under _)⟩
  · have he' : |e| = 1 := by nlinarith [sq_abs e, abs_nonneg e]
    simp [Line.pull, abs_mul, he', h.slope]
  · change d + e * (e * (l.z - d)) ∈ w.flat
    rw [pull_root he]
    exact h.root

lemma Last.pull {w : Envelope} (h : Last w) (he : e^2 = 1) (d : ℝ) :
    Last (Deferred.pull w d e) := by
  intro x
  obtain ⟨v,hv⟩ := h (d+e*x)
  refine ⟨v, fun y => ?_⟩
  obtain ⟨l,r,hl,hr,ha,hb,hz,hp⟩ := hv (d+e*y)
  refine ⟨l.pull d e, r.pull d e, hl.pull he d, hr.pull he d, ?_, ?_, ?_, ?_⟩
  · rwa [pull_value he]
  · rwa [pull_value he]
  · rw [pull_value he]
    change l.atPoint (d + e * (e * (r.z-d))) ≤ 0
    rwa [pull_root he]
  · rwa [pull_value he, pull_value he]

lemma Play.pull {k : ℕ} {w : Envelope} (h : Play k w) (he : e^2 = 1) (d : ℝ) :
    Play k (Deferred.pull w d e) := by
  induction k generalizing w with
  | zero =>
    obtain ⟨z,hz⟩ := h.inhabited
    exact ⟨⟨e*(z-d), by change d+e*(e*(z-d)) ∈ w.flat; rwa [pull_root he]⟩,
      fun t => h.2 _⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := h.inhabited
    refine ⟨⟨e*(z-d), by change d+e*(e*(z-d)) ∈ w.flat; rwa [pull_root he]⟩,
      fun t => h.2.1 _, fun hk => (h.2.2.1 hk).pull he d, fun x => ?_⟩
    obtain ⟨l,u,hl,ha,hsub,hlow,hdecr,hu⟩ := h.2.2.2 (d+e*x)
    refine ⟨l.pull d e, Deferred.pull u d e, hl.pull he d, ?_,
      fun _ hx => hsub hx, fun t ht => ?_, fun _ => hdecr _, ih hu⟩
    · rw [pull_value he]; exact ha
    · rw [pull_value he]; exact hlow _ ht

end ValueAdversary.Deferred
