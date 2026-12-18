/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Envelope
public import ReasLib.Optimization.Oracle.ValueLowerBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From interval replies to a product lower bound

A query spends one reply on a coordinate with maximal upper bound.
When all envelopes at a point lie below the exposed objective, its
value can never change. The protocol state can contain a full ordered
history, including all exact numerical answers.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

variable {ι : Type*} {R M p : ℝ}

local notation "V" => EuclideanSpace ℝ ι

namespace Envelope

/-- Active intervals together with the objective exposed so far. -/
structure Product (ι : Type*) (R M p : ℝ) where
  window : ι → Envelope
  left : ι → ℕ
  ready : ∀ i, Ready M p (left i) (window i)
  f : EuclideanSpace ℝ ι → ℝ
  convex : ConvexOn ℝ Set.univ f
  lip : Controlled f M
  nonneg : ∀ y, 0 ≤ f y
  flat : ∀ y : EuclideanSpace ℝ ι, (∀ i, y i ∈ (window i).flat) → f y = 0
  inside : ∀ i, (window i).flat ⊆ Set.Icc (-R) R

namespace Product

variable (s : Product ι R M p)

def fixed (y : V) : Prop := ∀ i, (s.window i).cap (y i) ≤ s.f y

theorem minimizer : ∃ z : V, (∀ i, |z i| ≤ R) ∧ s.f z = 0 := by
  choose u hu using fun i => (s.ready i).nonempty
  exact ⟨WithLp.toLp 2 u, fun i => abs_le.mpr (s.inside i (hu i)), s.flat _ hu⟩

private theorem affine_convex (i : ι) (m b : ℝ) :
    ConvexOn ℝ Set.univ (fun y : V => m * y i + b) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a c _ _ hac
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show c = 1 - a by linarith]
  exact le_of_eq (by ring)

private theorem lip_add (i : ι) {m b : ℝ} (hm : |m| ≤ M) :
    Controlled (fun y : V => max (s.f y) (m * y i + b)) M := by
  intro y z d hd h
  have hf := s.lip y z d hd h
  have he := mul_le_mul hm (h i) (abs_nonneg _) ((abs_nonneg m).trans hm)
  rw [← abs_mul] at he
  have hc := (le_abs_self _).trans he
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [hf, le_max_left (s.f z) (m * z i + b)])
    (by linarith only [hc, le_max_right (s.f z) (m * z i + b)])

variable [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem exists_active (hs : 0 < ∑ i, s.left i) :
    ∃ i, 0 < s.left i := by
  by_contra! h
  have he : (∑ i, s.left i) ≤ 0 := Finset.sum_nonpos fun i _ => h i
  exact not_lt_of_ge he hs

/-- Expose one value while keeping all earlier fixed points fixed. -/
theorem step (hp : 0 < p) (hs : 0 < ∑ i, s.left i) (x : V) :
    ∃ t : Product ι R M p, (∑ i, t.left i) + 1 = (∑ i, s.left i) ∧
      (∀ y, s.fixed y → t.fixed y ∧ t.f y = s.f y) ∧ t.fixed x ∧ p ≤ t.f x := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => (s.window j).cap (x j)) Finset.univ_nonempty
  have hx (j : ι) : (s.window j).cap (x j) ≤ (s.window i).cap (x i) :=
    hi j (Finset.mem_univ _)
  have hv : p ≤ (s.window i).cap (x i) := by
    obtain ⟨j,hj⟩ := s.exists_active hs
    have hr := s.ready j
    cases h : s.left j with
    | zero => omega
    | succ k =>
      rw [h] at hr
      exact (hr.2.1 _).trans (hx j)
  have hr := s.ready i
  cases h : s.left i with
  | zero =>
    rw [h] at hr
    exact False.elim ((not_le_of_gt hp) (hv.trans (hr.2 _).le))
  | succ k =>
    rw [h] at hr
    obtain ⟨u, m, b, r, hu⟩ := hr.2.2 (x i)
    let boxes := Function.update s.window i u
    let remaining := Function.update s.left i k
    have hs' (j : ι) : (boxes j).flat ⊆ (s.window j).flat := by
      by_cases he : j = i
      · subst j; simpa [boxes] using r.smaller
      · simp [boxes, he]
    have hd (j : ι) (z : ℝ) : (boxes j).cap z ≤ (s.window j).cap z := by
      by_cases he : j = i
      · subst j; simpa [boxes] using r.decreases z
      · simp [boxes, he]
    let t : Product ι R M p :=
      { window := boxes
        left := remaining
        ready := by
          intro j
          by_cases he : j = i
          · subst j; simpa [boxes, remaining] using hu
          · simpa [boxes, remaining, he] using s.ready j
        f := fun y => max (s.f y) (m * y i + b)
        convex := s.convex.sup (affine_convex i m b)
        lip := s.lip_add i r.slope
        nonneg := fun y => (s.nonneg y).trans (le_max_left _ _)
        flat := by
          intro y hy
          rw [s.flat y (fun j => hs' j (hy j))]
          exact max_eq_left (r.low _ (by simpa [boxes] using hy i))
        inside := fun j => (hs' j).trans (s.inside j) }
    have hnew : (s.window i).cap (x i) ≤ t.f x :=
      r.touches.symm.le.trans (le_max_right _ _)
    refine ⟨t, ?_, ?_, fun j => (hd j _).trans ((hx j).trans hnew), hv.trans hnew⟩
    · change (∑ j, Function.update s.left i k j) + 1 = _
      rw [Finset.sum_update_of_mem (Finset.mem_univ _),
        Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      omega
    · intro y hy
      have he : t.f y = s.f y := max_eq_left ((r.under _).trans (hy i))
      exact ⟨fun j => (hd j _).trans ((hy j).trans he.ge), he⟩

end Product

end Envelope

variable [Fintype ι] [Nonempty ι] {S : Type*}

namespace Protocol

open Envelope

variable (q : Protocol ι S)

/-- Any later objective respecting the fixed points replays the whole protocol,
including the numerical values supplied at each adaptive query. -/
theorem product_history (hM : 0 ≤ M) (hp : 0 < p) {w : Envelope} {k : ℕ}
    (hw : w.flat ⊆ Set.Icc (-R) R) (hr : Ready M p k w)
    {T : ℕ} (ht : T < Fintype.card ι * k) :
    ∃ (s : Product ι R M p) (a : S), (∑ i, s.left i) + T = Fintype.card ι * k ∧
      ∀ g : V → ℝ, (∀ y, s.fixed y → g y = s.f y) → q.run g T = a := by
  induction T with
  | zero =>
    let s : Product ι R M p :=
      { window := fun _ => w
        left := fun _ => k
        ready := fun _ => hr
        f := fun _ => 0
        convex := convexOn_const _ convex_univ
        lip := fun _ _ _ hd _ => by simpa using mul_nonneg hM hd
        nonneg := fun _ => le_rfl
        flat := fun _ _ => rfl
        inside := fun _ => hw }
    exact ⟨s, q.initial, by simp [s], fun _ _ => rfl⟩
  | succ T ih =>
    obtain ⟨s, a, hs, ha⟩ := ih (by omega)
    let x := q.query a
    obtain ⟨t, he, hold, hnew, -⟩ := s.step hp (by omega) x
    refine ⟨t, q.advance a (t.f x), by omega, fun g hg => ?_⟩
    have hq : q.run g T = a :=
      ha g fun y hy => (hg y (hold y hy).1).trans (hold y hy).2
    rw [run, hq]
    exact congrArg (q.advance a) (hg x hnew)

/-- Each coordinate supports `k` challenges. If there have been strictly fewer
than `card ι * k` queries, the protocol output can still be challenged. -/
theorem product_lower_bound (hM : 0 ≤ M) (hp : 0 < p) {w : Envelope} {k : ℕ}
    (hw : w.flat ⊆ Set.Icc (-R) R) (hr : Ready M p k w)
    {T : ℕ} (ht : T < Fintype.card ι * k) :
    ∃ (f : V → ℝ) (z : V), ConvexOn ℝ Set.univ f ∧ Controlled f M ∧
      (∀ y, 0 ≤ f y) ∧ (∀ i, |z i| ≤ R) ∧ f z = 0 ∧ p ≤ f (q.output (q.run f T)) := by
  obtain ⟨s, a, hs, ha⟩ := q.product_history hM hp hw hr ht
  obtain ⟨t, -, hold, -, hprice⟩ := s.step hp (by omega) (q.output a)
  obtain ⟨z, hz, hz'⟩ := t.minimizer
  have he := ha t.f (fun y hy => (hold y hy).2)
  exact ⟨t.f, z, t.convex, t.lip, t.nonneg, hz, hz', by rw [he]; exact hprice⟩

end Protocol

end ValueAdversary
