/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.CoordinateCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact value replies for a maximum of coordinate cuts

The state records a box of zeroes and an upper bound per coordinate.
When all these bounds are dominated by the objective at a point, its
exact value is fixed under all future refinements.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

variable {p : Plan} {ι : Type*} {R M : ℝ}

local notation "V" => EuclideanSpace ℝ ι

def Inside (w : ι → Window p) (x : V) : Prop :=
  ∀ i, |x i - (w i).center| ≤ (w i).radius

/-- A dimension-independent Lipschitz bound in the coordinate sup norm. -/
def Controlled (f : V → ℝ) (M : ℝ) : Prop :=
  ∀ (x y : V) (d : ℝ), 0 ≤ d → (∀ i, |x i - y i| ≤ d) → f x - f y ≤ M * d

structure Stage (p : Plan) (ι : Type*) (R M : ℝ) where
  w : ι → Window p
  count : ι → ℕ
  depth : ∀ i, (w i).depth = count i
  f : EuclideanSpace ℝ ι → ℝ
  convex : ConvexOn ℝ Set.univ f
  lip : Controlled f M
  nonneg : ∀ x, 0 ≤ f x
  flat : ∀ x, Inside w x → f x = 0
  included : ∀ x, Inside w x → ∀ i, |x i| ≤ R
  slope : ∀ i, (w i).slope ≤ M
  size : ∀ i, (w i).slope * (w i).radius = M * R * p.weight (count i)

namespace Stage

def start (ι : Type*) (hr : 0 ≤ R) (hm : 0 ≤ M) : Stage p ι R M where
  w := fun _ => ⟨0, 0, R, M, hr, hm⟩
  count := fun _ => 0
  depth := fun _ => rfl
  f := fun _ => 0
  convex := convexOn_const _ convex_univ
  lip := fun _ _ _ hd _ => by simpa using mul_nonneg hm hd
  nonneg := fun _ => le_rfl
  flat := fun _ _ => rfl
  included := fun _ hx i => by simpa using hx i
  slope := fun _ => le_rfl
  size := fun _ => by simp [Plan.weight]

variable (s : Stage p ι R M)

def Fixed (x : V) : Prop := ∀ i, (s.w i).cap (x i) ≤ s.f x

theorem minimizer :
    ∃ x : V, (∀ i, |x i| ≤ R) ∧ s.f x = 0 := by
  let x : V := WithLp.toLp 2 fun i => (s.w i).center
  have hi : Inside s.w x := by
    intro i
    change |(s.w i).center - (s.w i).center| ≤ _
    simpa using (s.w i).hr
  exact ⟨x, s.included x hi, s.flat x hi⟩

variable [DecidableEq ι]

def boxes (x : V) (i : ι) := Function.update s.w i ((s.w i).shrink (x i))

theorem smaller {x y : V} {i : ι} (hy : Inside (s.boxes x i) y) :
    Inside s.w y := by
  intro j
  have hj := hy j
  by_cases h : j = i
  · subst j
    exact (s.w i).subset (x i) (y i) (by simpa [boxes] using hj)
  · simpa [boxes, h] using hj

/-- Refine one coordinate by a cut exposed at `x`. -/
def add (x : V) (i : ι) : Stage p ι R M where
  w := s.boxes x i
  count := Function.update s.count i (s.count i + 1)
  depth := by
    intro j
    by_cases h : j = i
    · subst j
      simp [boxes, Window.shrink, s.depth]
    · simp [boxes, h, s.depth]
  f := fun y => max (s.f y) ((s.w i).cut (x i) (y i))
  convex := s.convex.sup ((s.w i).convex (x i) i)
  lip := by
    intro y z d hd h
    have hf := s.lip y z d hd h
    have hc := (le_abs_self _).trans ((s.w i).difference (x i) (y i) (z i)).le
    have hh := hc.trans (mul_le_mul (s.slope i) (h i) (abs_nonneg _) ((s.w i).hm.trans (s.slope i)))
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [hf, le_max_left (s.f z) ((s.w i).cut (x i) (z i))])
      (by linarith only [hh, le_max_right (s.f z) ((s.w i).cut (x i) (z i))])
  nonneg := fun y => (s.nonneg y).trans (le_max_left _ _)
  flat := by
    intro y hy
    rw [s.flat y (s.smaller hy)]
    exact max_eq_left ((s.w i).cut_nonpos (x i) (y i) (by simpa [boxes] using hy i))
  included := fun y hy => s.included y (s.smaller hy)
  slope := by
    intro j
    by_cases h : j = i
    · subst j
      simp only [boxes, Function.update_self, Window.shrink]
      linarith [(s.w i).hm, s.slope i]
    · simpa [boxes, h] using s.slope j
  size := by
    intro j
    by_cases h : j = i
    · subst j
      simp only [boxes, Function.update_self, Window.mass, s.size, s.depth, Plan.weight]
      ring
    · simpa [boxes, h] using s.size j

theorem preserves {y : V} (hy : s.Fixed y) (x : V) (i : ι) :
    (s.add x i).Fixed y ∧ (s.add x i).f y = s.f y := by
  have he : (s.add x i).f y = s.f y :=
    max_eq_left (((s.w i).cut_le _ _).trans (hy i))
  refine ⟨?_, he⟩
  intro j
  rw [he]
  change (s.boxes x i j).cap (y j) ≤ _
  by_cases h : j = i
  · subst j
    simpa [boxes] using ((s.w i).cap_le (x i) (y i)).trans (hy i)
  · simpa [boxes, h] using hy j

theorem exposed (x : V) (i : ι)
    (hi : ∀ j, (s.w j).cap (x j) ≤ (s.w i).cap (x i)) :
    (s.add x i).Fixed x := by
  intro j
  have he : (s.w i).cap (x i) ≤ (s.add x i).f x := by
    rw [← (s.w i).cut_eq (x i)]
    exact le_max_right _ _
  change (s.boxes x i j).cap (x j) ≤ _
  by_cases h : j = i
  · subst j
    simpa [boxes] using ((s.w i).cap_le (x i) (x i)).trans he
  · simpa [boxes, h] using (hi j).trans he

theorem cost [Fintype ι] (x : V) (i : ι) :
    ∑ j, (s.add x i).count j = (∑ j, s.count j) + 1 := by
  change ∑ j, Function.update s.count i (s.count i + 1) j = _
  rw [Finset.sum_update_of_mem (Finset.mem_univ _),
    Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  omega

theorem price (x : V) (i : ι) :
    p.a (s.count i) * (M * R * p.weight (s.count i)) ≤ (s.add x i).f x := by
  rw [← s.size, ← s.depth]
  exact ((s.w i).cap_lower (x i)).trans (by rw [← (s.w i).cut_eq]; exact le_max_right _ _)

end Stage

end ValueAdversary
