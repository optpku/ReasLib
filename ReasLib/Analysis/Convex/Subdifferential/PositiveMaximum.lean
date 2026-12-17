/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Positivity
public import ReasLib.Analysis.Seminorm.DualNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Strict positivity by adjoining a norm term -/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- To prove strict positivity after adjoining a norm it suffices to
have one bounded supporting vector at each interior point. No support
or continuity of the objective at a boundary point is needed. -/
theorem StrictlyPositiveOn.max_of_bounded_interior_supports
    {Q : Set E} (p : Seminorm ℝ E) [Seminorm.IsNorm p] {L : ℝ} (hL : 0 ≤ L)
    {f : E → ℝ} (hout : ∀ z ∉ Q, f z ≤ L * p z)
    (hs : ∀ z ∈ interior Q, ∃ v ∈ subdifferentialWithin Q f z, p.dualNorm v ≤ L) :
    StrictlyPositiveOn Q (fun z => max (f z) (L * p z)) := by
  intro x y g hx _ hg
  let a := fun z => max (f z) (L * p z)
  have hsupport (z : E) : a x + inner ℝ g (z - x) ≤ a z :=
    (mem_subdifferentialWithin_iff.mp hg).2 (Set.mem_univ z)
  -- The support is bounded on the complement by the norm branch.
  -- This estimate is closed even if the maximum itself jumps.
  let K := {z : E | a x + inner ℝ g (z - x) ≤ L * p z}
  have hclosed : IsClosed K :=
    isClosed_le (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))
      (continuous_const.mul p.continuous_of_finiteDimensional)
  have houtside : closure Qᶜ ⊆ K := by
    refine closure_minimal ?_ hclosed
    intro z hz
    exact (hsupport z).trans (max_le (hout z hz) le_rfl)
  -- Evaluate the affine support at the reflection of y through x.
  let z := x + (x - y)
  have hz : z - x = x - y := by dsimp [z]; abel
  have htri : p (x - y) ≤ p x + p y := by
    simpa [sub_eq_add_neg] using map_add_le_add p x (-y)
  have ha : L * p x ≤ a x := le_max_right _ _
  have hb : L * p y ≤ a y := le_max_right _ _
  have he : L * p z ≤ a x + L * p (x - y) := by
    have ht := mul_le_mul_of_nonneg_left (map_add_le_add p x (x - y)) hL
    dsimp only [z]
    linarith only [ht, ha]
  have hpair : a x + inner ℝ g (z - x) ≤ a x + L * p (x - y) := by
    by_cases hi : z ∈ interior Q
    · obtain ⟨v, hv, hvL⟩ := hs z hi
      have hvx := (mem_subdifferentialWithin_iff.mp hv).2 hx
      rw [← neg_sub z x, inner_neg_right, hz] at hvx
      have hlin := (p.inner_le_dualNorm_mul (x - y) v).trans
        (mul_le_mul_of_nonneg_right hvL (apply_nonneg _ _))
      apply (hsupport z).trans
      exact max_le (by linarith only [hvx, hlin, (show f x ≤ a x from le_max_left _ _)]) he
    · have hz' : z ∈ closure Qᶜ := by rw [closure_compl]; exact hi
      exact le_trans (houtside hz') he
  rw [hz, show inner ℝ g (x - y) = -inner ℝ g (y - x) by
    rw [← neg_sub y x, inner_neg_right]] at hpair
  change 0 ≤ a y + a x + inner ℝ g (y - x)
  linarith only [ha, hb, hpair, mul_le_mul_of_nonneg_left htri hL]
