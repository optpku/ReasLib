/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Product
public import ReasLib.Optimization.Oracle.Deferred.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The last reply and the proposed output on the sole remaining coordinate
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

variable {ι : Type*} {R : ℝ}
local notation "V" => EuclideanSpace ℝ ι

variable [Fintype ι] {S : Type*}

/-- At the last query there is just one unit of capacity left. We can
use its ambiguity without shrinking any other active window. -/
theorem finish (q : Protocol ι S) {w : Envelope} {k j : ℕ}
    (hw : w.flat ⊆ Set.Icc (-R) R) (hr : Play k w)
    (ht : j+1 = Fintype.card ι * k) :
    ∃ (f : V → ℝ) (z : V), ConvexOn ℝ Set.univ f ∧ Controlled f 1 ∧
      (∀ x, 0 ≤ f x) ∧ (∀ i, |z i| ≤ R) ∧ f z = 0 ∧ 1 ≤ f (q.output (q.run f (j+1))) := by
  obtain ⟨s,a,hs,ha⟩ := history q hw hr (T := j) (by omega)
  obtain ⟨i,hi⟩ := s.active (by omega)
  have hb : s.left i ≤ ∑ u, s.left u :=
    Finset.single_le_sum (fun u _ => Nat.zero_le (s.left u)) (Finset.mem_univ i)
  have hc := s.ok i
  rw [show s.left i = 1 by omega] at hc
  let x := q.query a
  obtain ⟨v,hv⟩ := hc.2.2.1 rfl (x i)
  let b := q.advance a (max (s.f x) v)
  let y := q.output b
  obtain ⟨l,r,hl,hr,he,hd,hlo,hy⟩ := hv (y i)
  let g : V → ℝ := fun t => max (s.f t) (l.lift i t)
  let f : V → ℝ := fun t => max (g t) (r.lift i t)
  have hf (t : V) : f t = max (s.f t) (max (l.atPoint (t i)) (r.atPoint (t i))) :=
    max_assoc _ _ _
  have ht' : q.run f j = a := by
    apply ha
    intro t h
    rw [hf]
    exact max_eq_left (max_le ((hl.under _).trans (h i)) ((hr.under _).trans (h i)))
  have hb' : q.run f (j+1) = b := by
    rw [Protocol.run, ht']
    change q.advance a (f x) = _
    rw [hf, he, max_eq_left hd]
  obtain ⟨z,hz,hz',hi'⟩ := s.realize i hr.root
  refine ⟨f, z, (s.convex.sup (l.convex i)).sup (r.convex i),
    Line.add_to i (Line.add_to i s.lip hl.slope) hr.slope, ?_, hz, ?_, ?_⟩
  · intro t
    rw [hf]
    exact (s.nonneg t).trans (le_max_left _ _)
  · rw [hf, hz', hi']
    exact max_eq_left (max_le hlo (by simp [Line.atPoint]))
  · rw [hb', hf]
    exact hy.trans (le_max_right _ _)

/-- A certificate at exactly four queries per dimension. -/
theorem four (q : Protocol ι S) (hn : 0 < Fintype.card ι) :
    ∃ (f : V → ℝ) (z : V), ConvexOn ℝ Set.univ f ∧ Controlled f 1 ∧
      (∀ x, 0 ≤ f x) ∧ (∀ i, |z i| ≤ 425) ∧ f z = 0 ∧
        1 ≤ f (q.output (q.run f (4*Fintype.card ι))) := by
  obtain ⟨w,hw,_,hp⟩ := Four.origin_can
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*Fintype.card ι ≠ 0 by omega)
  rw [hj]
  exact finish q (R := 425) hw hp (by omega)

end ValueAdversary.Deferred
