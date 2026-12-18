/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Scalar.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A decision tree for exact real-valued queries

The query, all later queries, and the output may depend arbitrarily on
previous answers. Changes of scale are performed on the tree itself. A
smaller interval then needs to preserve only the answers preceding it.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Scalar

inductive Script : ℕ → Type
  | answer : ℝ → Script 0
  | ask {n : ℕ} : ℝ → (ℝ → Script n) → Script (n+1)

namespace Script

variable {n : ℕ}

def run (f : ℝ → ℝ) : {n : ℕ} → Script n → ℝ
  | _, .answer x => x
  | _, .ask x p => run f (p (f x))

def map (q : ℝ → ℝ) (a : ℝ → ℝ → ℝ) : {n : ℕ} → Script n → Script n
  | _, .answer x => .answer (q x)
  | _, .ask x p => .ask (q x) (fun y => map q a (p (a x y)))

theorem run_map (q : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (p : Script n) (f : ℝ → ℝ) :
    (p.map q a).run f = q (p.run (fun x => a x (f (q x)))) := by
  induction p with
  | answer => rfl
  | ask x p ih =>
    rw [map, run, run, ih]

end Script

namespace Frame

variable {s t : Frame} {f : ℝ → ℝ} {c d x y v : ℝ} {n : ℕ}

def mirror (s : Frame) (p : Script n) :=
  p.map (fun x => -s.r*x) (fun _ y => y)

/-- A witness need not minimize the function. Beating the output by `v`
somewhere in the allowed interval suffices. -/
def Gap (s : Frame) (p : Script n) (v : ℝ) :=
  ∃ (f : ℝ → ℝ) (z : ℝ), s.Fits f ∧ z ∈ Set.Icc (-s.a) s.b ∧ f z + v ≤ f (p.run f)

def Hard (s : Frame) (c : ℝ) (n : ℕ) := ∀ p : Script n, s.Gap p (c^n)

theorem of_mirror {p : Script n} (h : s.flip.Gap (s.mirror p) v) : s.Gap p v := by
  obtain ⟨f,z,hf,hz,hgap⟩ := h
  refine ⟨fun x => f (-s.r*x), z/(-s.r), hf.reflect, reflect_mem hz, ?_⟩
  have hr := s.hr
  rw [mirror, Script.run_map] at hgap
  dsimp only
  rw [mul_div_cancel₀ _ (by linarith : -s.r ≠ 0)]
  exact hgap

theorem Hard.flip (h : s.Hard c n) : s.flip.Hard c n := by
  intro p
  apply of_mirror
  rw [flip_flip]
  exact h _

def reply (s t : Frame) (d x : ℝ) := max (s.r*x) ((1+t.r)*d + t.r*x)

theorem Placement.transfer {m : ℕ} (hp : Placement s t c d)
    (p : Script n) (q : Script m)
    (he : ∀ f, t.Fits f → p.run (s.insert c d f) = q.run (s.insert c d f))
    (hg : t.Gap (q.map (fun x => (x+d)/c) (fun x y => max (s.r*x) (d+c*y))) v) :
    s.Gap p (c*v) := by
  obtain ⟨f,z,hf,hz,hgap⟩ := hg
  refine ⟨s.insert c d f, c*z-d, hp.fits hf, hp.mem hz, ?_⟩
  rw [Script.run_map] at hgap
  change f z + v ≤ f ((q.run (s.insert c d f)+d)/c) at hgap
  rw [hp.inside hf hz.2, he f hf]
  apply le_trans _ (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hgap hp.scale.le]

/-- Pick the new left interval when the query is at or beyond its
right boundary. Its answer is then already fixed. -/
theorem Placement.immediate (hp : Placement s t c d) (hx : c*t.b-d ≤ x)
    (p : ℝ → Script n) (ht : t.Hard c n) :
    s.Gap (.ask x p) (c^(n+1)) := by
  rw [pow_succ']
  apply hp.transfer _ (p (s.reply t d x)) _ (ht _)
  intro f hf
  rw [Script.run, hp.above hf hx]
  rfl

/-- With the same answer at the first query, the next query to the right
also has a fixed answer. Two calls are thus charged to one substitution. -/
theorem Placement.delayed (hp : Placement s t (c^2) d) (hx : c^2*t.b-d ≤ x)
    {u : ℝ} (hu : x ≤ u) (p : ℝ → Script (n+1)) (q : ℝ → Script n)
    (he : p (s.reply t d x) = .ask u q) (ht : t.Hard c n) :
    s.Gap (.ask x p) (c^(n+1+1)) := by
  rw [show c^(n+1+1) = c^2*c^n by rw [← pow_add, show 2+n = n+1+1 by omega]]
  apply hp.transfer _ (q (s.reply t d u)) _ (ht _)
  intro f hf
  rw [Script.run, hp.above hf hx]
  change (p (s.reply t d x)).run _ = _
  rw [he, Script.run, hp.above hf (hx.trans hu)]
  rfl

/-- When the second action is the algorithm's output there is no need
to preserve an interval. Its endpoint value supplies the gap. -/
theorem Placement.last (hp : Placement s t (c^2) d) (hx : c^2*t.b-d ≤ x)
    {u : ℝ} (hu : x ≤ u) (p : ℝ → Script 0)
    (he : p (s.reply t d x) = .answer u) (hlarge : c ≤ c^2*(t.r*t.b)) :
    s.Gap (.ask x p) (c^1) := by
  refine ⟨s.insert (c^2) d t.base, c^2*0-d, hp.fits t.base_fits,
    hp.mem ⟨neg_nonpos.mpr t.ha,t.hb⟩, ?_⟩
  rw [Script.run, hp.above t.base_fits hx]
  change _ ≤ s.insert _ _ _ ((p (s.reply t d x)).run _)
  rw [he, Script.run, hp.inside t.base_fits t.hb, hp.above t.base_fits (hx.trans hu), pow_one]
  have h0 : t.base 0 = 0 := by simp [base]
  rw [h0]
  apply le_trans _ (le_max_right _ _)
  linarith only [hlarge, mul_le_mul_of_nonneg_left (hx.trans hu) t.hr.le]

/-- A final left substitution can defeat any fixed output on its right. -/
theorem Placement.terminal (hp : Placement s t 1 d) (hx : 1*t.b-d ≤ x)
    (hprice : 1 ≤ t.r*(x+d)) :
    s.Gap (.answer x) (v^0) := by
  refine ⟨s.insert 1 d t.base, 1*0-d, hp.fits t.base_fits,
    hp.mem ⟨neg_nonpos.mpr t.ha,t.hb⟩, ?_⟩
  rw [Script.run, hp.inside t.base_fits t.hb, hp.above t.base_fits hx, pow_zero]
  have h0 : t.base 0 = 0 := by simp [base]
  rw [h0]
  apply le_trans _ (le_max_right _ _)
  linarith only [hprice]

end Frame

end ValueAdversary.Scalar
