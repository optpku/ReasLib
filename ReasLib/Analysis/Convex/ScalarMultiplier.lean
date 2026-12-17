/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar multiplier for one convex inequality

The slopes from points with positive constraint value are bounded above by the
slopes from strictly feasible points. Their nonnegative supremum is a multiplier.
This argument needs neither topology on the domain nor a separation theorem.
-/

public section

open Set

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
  {D : Set E} {g u : E → ℝ}

/-- Compare the ratios on the two sides of a convex constraint. -/
theorem ConvexOn.slope_le_of_sublevel
    (hg : ConvexOn ℝ D g) (hu : ConcaveOn ℝ D u)
    (h : ∀ z ∈ D, g z ≤ 0 → u z ≤ 0)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hp : 0 < g x) (hn : g y < 0) :
    u x / g x ≤ u y / g y := by
  let a := -g y / (g x - g y)
  let b := g x / (g x - g y)
  have hden := sub_pos.mpr (hn.trans hp)
  have ha : 0 ≤ a := (div_pos (neg_pos.mpr hn) hden).le
  have hb : 0 ≤ b := (div_pos hp hden).le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, neg_add_eq_sub, div_self hden.ne']
  have hz : g (a • x + b • y) ≤ 0 := by
    apply (hg.2 hx hy ha hb hab).trans
    simp only [smul_eq_mul, a, b, div_mul_eq_mul_div, ← add_div]
    ring_nf
    exact le_rfl
  have hmix := (hu.2 hx hy ha hb hab).trans (h _ (hg.1 hx hy ha hb hab) hz)
  simp only [smul_eq_mul, a, b, div_mul_eq_mul_div, ← add_div] at hmix
  have hnum := (div_le_iff₀ hden).mp hmix
  rw [div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff_of_neg hn]
  linarith

/-- A concave function nonpositive on a convex sublevel admits a nonnegative
scalar multiplier, provided the constraint is strictly feasible somewhere. -/
theorem ConvexOn.exists_nonneg_multiplier_of_sublevel
    (hg : ConvexOn ℝ D g) (hu : ConcaveOn ℝ D u)
    (h : ∀ z ∈ D, g z ≤ 0 → u z ≤ 0)
    (hstrict : ∃ z ∈ D, g z < 0) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ D, u x ≤ r * g x := by
  let S := insert (0 : ℝ) {q | ∃ x ∈ D, 0 < g x ∧ u x / g x = q}
  have h0 : 0 ∈ S := Or.inl rfl
  have hne : S.Nonempty := ⟨0, h0⟩
  have upper {y : E} (hy : y ∈ D) (hn : g y < 0) : u y / g y ∈ upperBounds S := by
    rintro q (rfl | ⟨x,hx,hp,rfl⟩)
    · exact div_nonneg_of_nonpos (h y hy hn.le) hn.le
    · exact hg.slope_le_of_sublevel hu h hx hy hp hn
  obtain ⟨z,hz,hgz⟩ := hstrict
  have hb : BddAbove S := ⟨_, upper hz hgz⟩
  refine ⟨sSup S, le_csSup hb h0, fun x hx => ?_⟩
  rcases lt_trichotomy (g x) 0 with hn | he | hp
  · exact (le_div_iff_of_neg hn).mp (csSup_le hne (upper hx hn))
  · simpa [he] using h x hx he.le
  · exact (div_le_iff₀ hp).mp (le_csSup hb (Or.inr ⟨x, hx, hp, rfl⟩))
