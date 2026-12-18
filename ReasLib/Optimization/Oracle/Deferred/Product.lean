/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Window
public import ReasLib.Optimization.Oracle.ValueLowerBound
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An ordered history for a product of windows with an ambiguous final reply
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

variable {ι : Type*} {R : ℝ}
local notation "V" => EuclideanSpace ℝ ι

def Line.lift (l : Line) (i : ι) : V → ℝ := fun y => l.atPoint (y i)

lemma Line.convex (l : Line) (i : ι) : ConvexOn ℝ Set.univ (l.lift i) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a c _ _ hac
  simp only [Line.lift, Line.atPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show c = 1 - a by linarith]
  exact le_of_eq (by ring)

lemma Line.add_to {l : Line} (i : ι) {g : V → ℝ}
    (hg : Controlled g 1) (hm : |l.m| ≤ 1) :
    Controlled (fun y => max (g y) (l.lift i y)) 1 := by
  intro y z d hd h
  have hf := hg y z d hd h
  have he := mul_le_mul hm (h i) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at he
  have hc := (le_abs_self _).trans he
  rw [sub_le_iff_le_add]
  refine max_le (by linarith only [hf, le_max_left (g z) (l.lift i z)]) ?_
  have ht := le_max_right (g z) (l.lift i z)
  unfold Line.lift Line.atPoint at ht ⊢
  linarith only [hc, ht]

structure State (ι : Type*) (R : ℝ) where
  w : ι → Envelope
  left : ι → ℕ
  ok : ∀ i, Play (left i) (w i)
  f : EuclideanSpace ℝ ι → ℝ
  convex : ConvexOn ℝ Set.univ f
  lip : Controlled f 1
  nonneg : ∀ y, 0 ≤ f y
  flat : ∀ y : EuclideanSpace ℝ ι, (∀ i, y i ∈ (w i).flat) → f y = 0
  inside : ∀ i, (w i).flat ⊆ Set.Icc (-R) R

namespace State

variable (s : State ι R)

def fixed (y : V) : Prop := ∀ i, (s.w i).cap (y i) ≤ s.f y

lemma realize (i : ι) {z : ℝ} (hz : z ∈ (s.w i).flat) :
    ∃ y : V, (∀ j, |y j| ≤ R) ∧ s.f y = 0 ∧ y i = z := by
  classical
  choose b hb using fun j => (s.ok j).inhabited
  let y := WithLp.toLp 2 (Function.update b i z)
  have hy (j : ι) : y j ∈ (s.w j).flat := by
    by_cases he : j = i
    · subst j; simpa [y] using hz
    · simpa [y, he] using hb j
  exact ⟨y, fun j => abs_le.mpr (s.inside j (hy j)), s.flat y hy, by simp [y]⟩

variable [Fintype ι]

lemma active (hs : 0 < ∑ i, s.left i) : ∃ i, 0 < s.left i := by
  by_contra! h
  exact hs.not_ge (Finset.sum_nonpos fun i _ => h i)

theorem step (hs : 0 < ∑ i, s.left i) (x : V) :
    ∃ t : State ι R, (∑ i, t.left i) + 1 = (∑ i, s.left i) ∧
      (∀ y, s.fixed y → t.fixed y ∧ t.f y = s.f y) ∧ t.fixed x := by
  classical
  obtain ⟨j,hj⟩ := s.active hs
  let live := Finset.univ.filter fun i => 0 < s.left i
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image live
    (fun q => (s.w q).cap (x q)) ⟨j, by simp [live,hj]⟩
  have h := s.ok i
  have ha : 0 < s.left i := (Finset.mem_filter.mp hi).2
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [hk] at h
  have htop (q : ι) : (s.w q).cap (x q) ≤ (s.w i).cap (x i) := by
    by_cases hp : 0 < s.left q
    · exact hm q (by simp [live,hp])
    · have hq := s.ok q
      rw [show s.left q = 0 by omega] at hq
      exact (hq.2 _).le.trans (h.2.1 _)
  obtain ⟨l,u,hl,ht,hu,hlo,hcap,hplay⟩ := h.2.2.2 (x i)
  let boxes := Function.update s.w i u
  let remaining := Function.update s.left i k
  have hsub (q : ι) : (boxes q).flat ⊆ (s.w q).flat := by
    by_cases he : q = i
    · subst q; simpa [boxes] using hu
    · simp [boxes, he]
  have hdecr (q : ι) (t : ℝ) : (boxes q).cap t ≤ (s.w q).cap t := by
    by_cases he : q = i
    · subst q; simpa [boxes] using hcap t
    · simp [boxes, he]
  let o : State ι R := {
    w := boxes
    left := remaining
    ok := by
      intro q
      by_cases he : q = i
      · subst q; simpa [boxes, remaining] using hplay
      · simpa [boxes, remaining, he] using s.ok q
    f := fun y => max (s.f y) (l.lift i y)
    convex := s.convex.sup (l.convex i)
    lip := Line.add_to i s.lip hl.slope
    nonneg := fun y => (s.nonneg y).trans (le_max_left _ _)
    flat := by
      intro y hy
      rw [s.flat y (fun q => hsub q (hy q))]
      exact max_eq_left (hlo _ (by simpa [boxes] using hy i))
    inside := fun q => (hsub q).trans (s.inside q)
  }
  have hnew : (s.w i).cap (x i) ≤ o.f x := ht.ge.trans (le_max_right _ _)
  refine ⟨o, ?_, ?_, fun q => (hdecr q _).trans ((htop q).trans hnew)⟩
  · change (∑ q, Function.update s.left i k q) + 1 = _
    rw [Finset.sum_update_of_mem (Finset.mem_univ _),
      Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    omega
  · intro y hy
    have he : o.f y = s.f y := max_eq_left ((hl.under _).trans (hy i))
    exact ⟨fun q => (hdecr q _).trans ((hy q).trans he.ge), he⟩

end State

variable [Fintype ι] {S : Type*}

/-- The answers have their actual values throughout the adaptive run. -/
theorem history (q : Protocol ι S) {w : Envelope} {k : ℕ}
    (hw : w.flat ⊆ Set.Icc (-R) R) (hr : Play k w)
    {T : ℕ} (ht : T < Fintype.card ι * k) :
    ∃ (s : State ι R) (a : S), (∑ i, s.left i) + T = Fintype.card ι * k ∧
      ∀ g : V → ℝ, (∀ y, s.fixed y → g y = s.f y) → q.run g T = a := by
  induction T with
  | zero =>
    let s : State ι R :=
      { w := fun _ => w
        left := fun _ => k
        ok := fun _ => hr
        f := fun _ => 0
        convex := convexOn_const _ convex_univ
        lip := fun _ _ _ hd _ => by simpa
        nonneg := fun _ => le_rfl
        flat := fun _ _ => rfl
        inside := fun _ => hw }
    exact ⟨s, q.initial, by simp [s], fun _ _ => rfl⟩
  | succ T ih =>
    obtain ⟨s, a, hs, ha⟩ := ih (by omega)
    let x := q.query a
    obtain ⟨t, he, hold, hnew⟩ := s.step (by omega) x
    refine ⟨t, q.advance a (t.f x), by omega, fun g hg => ?_⟩
    have hq : q.run g T = a :=
      ha g fun y hy => (hg y (hold y hy).1).trans (hold y hy).2
    rw [Protocol.run, hq]
    exact congrArg (q.advance a) (hg x hnew)

end ValueAdversary.Deferred
