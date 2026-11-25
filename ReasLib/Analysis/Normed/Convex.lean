module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

universe u

/-- The squared norm is convex on a real seminormed space, by convexity and nonnegativity
of the norm. -/
theorem convexOn_univ_norm_sq {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ (Set.univ : Set E) (fun x ↦ ‖x‖ ^ 2) :=
  (convexOn_univ_norm : ConvexOn ℝ (Set.univ : Set E) (fun x ↦ ‖x‖)).pow
    (fun x _ ↦ norm_nonneg x) 2

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real-valued norm fails to be linear on a nontrivial real normed space, since it
takes equal values on a nonzero vector and its negative. -/
theorem not_isLinearMap_norm [Nontrivial E] : ¬ IsLinearMap ℝ (norm : E → ℝ) := by
  intro hlinear
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hmap : ‖x‖ = (-1 : ℝ) * ‖x‖ := by
    simpa [smul_eq_mul] using hlinear.map_smul (-1 : ℝ) x
  have hnorm : ‖x‖ = 0 := by
    linarith [hmap]
  exact hx (norm_eq_zero.mp hnorm)

/-- The half squared norm is convex on a real normed space. -/
lemma half_norm_sq_convexOn_univ :
    ConvexOn ℝ Set.univ (fun x : E ↦ (‖x‖ ^ 2) / 2) := by
  simpa [one_div, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (convexOn_univ_norm_sq (E := E)).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)

/-- The norm function is not strictly convex on the whole space of a nontrivial real normed vector
space. -/
theorem norm_not_strictConvexOn_univ [Nontrivial E] :
    ¬ StrictConvexOn ℝ (Set.univ : Set E) (norm : E → ℝ) := by
  intro hstrict
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hlt :
      ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (0 : E)‖ <
        (1 / 2 : ℝ) • ‖x‖ + (1 / 2 : ℝ) • ‖(0 : E)‖ :=
    hstrict.2 (by simp) (by simp) hx (by norm_num) (by norm_num) (by norm_num)
  -- Homogeneity and the norm of zero give equality along the segment from zero to x.
  have hleft :
      ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (0 : E)‖ = (1 / 2 : ℝ) * ‖x‖ := by
    rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hright :
      (1 / 2 : ℝ) • ‖x‖ + (1 / 2 : ℝ) • ‖(0 : E)‖ = (1 / 2 : ℝ) * ‖x‖ := by
    simp [smul_eq_mul]
  rw [hleft, hright] at hlt
  exact lt_irrefl _ hlt

/-- On a nontrivial real normed space, the norm admits no modulus of uniform convexity on
the whole space that is positive at every nonzero real argument. Such a modulus would imply
strict convexity of the norm on the whole space. -/
theorem norm_not_uniformConvexOn_univ [Nontrivial E] :
    ¬ ∃ φ : ℝ → ℝ,
      (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < φ r) ∧ UniformConvexOn (Set.univ : Set E) φ (norm : E → ℝ) := by
  rintro ⟨φ, hφ, hunif⟩
  exact norm_not_strictConvexOn_univ (hunif.strictConvexOn fun r hr ↦ hφ (r := r) hr)

end

noncomputable section

@[expose] public section

/-- The negative half squared norm is the real-valued function `x ↦ -‖x‖² / 2`. -/
def negative_half_norm_sq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ℝ := -(‖x‖ ^ 2 / 2)

/-- The negative half squared norm is concave on every real normed space. -/
theorem negative_half_norm_sq_concaveOn_univ {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ConcaveOn ℝ Set.univ (negative_half_norm_sq (E := E)) := by
  rw [← neg_convexOn_iff]
  change ConvexOn ℝ Set.univ (fun x : E ↦ -negative_half_norm_sq x)
  simpa [negative_half_norm_sq, one_div, div_eq_mul_inv, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc] using (half_norm_sq_convexOn_univ (E := E))

end

@[expose] public section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of the difference is jointly convex on the product of a real normed space
with itself. -/
theorem convexOn_univ_norm_sub_pair :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖p.1 - p.2‖) := by
  let g : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E - LinearMap.snd ℝ E E
  exact (convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : E → ℝ)).comp_linearMap g

/-- Metric distance is jointly convex on the product of a real normed space with itself. -/
theorem convexOn_univ_dist_pair :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ dist p.1 p.2) := by
  simpa only [dist_eq_norm] using (convexOn_univ_norm_sub_pair (E := E))

end
