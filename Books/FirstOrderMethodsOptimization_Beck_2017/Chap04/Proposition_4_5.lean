module

public import ReasLib.Analysis.Convex.DistancePotential

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Proposition 4.5: at a point `y ∈ C`, the distance potential reduces to
`‖y‖² / 2`. -/
#check (_root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem :
  ∀ (C : Set E) {y : E}, y ∈ C → euclidean_distance_potential C y = ‖y‖ ^ 2 / 2)

/- Helper for Proposition 4.5: a point outside a closed convex set admits a strictly separating
inner-product direction. -/
#check (_root_.existsStrictSeparatingInner :
  ∀ (C : Set E) {y : E}, IsClosed C → Convex ℝ C → y ∉ C →
    ∃ u : E, ∃ α : ℝ, (∀ c ∈ C, inner ℝ c u < α) ∧ α < inner ℝ y u)

/- Helper for Proposition 4.5: along a direction whose inner products with points of `C` are
strictly below `α`, the distance potential grows at most linearly with slope `α`. -/
#check (_root_.euclideanDistancePotential_smul_le_of_strictUpperBound :
  ∀ (C : Set E), C.Nonempty → ∀ (u : E) (α t : ℝ),
    (∀ c ∈ C, inner ℝ c u < α) → 0 ≤ t →
      euclidean_distance_potential C (t • u) ≤ t * α)

/- Proposition 4.5: for a nonempty closed convex set `C` in a Euclidean space, the conjugate of
`x ↦ 1/2 ‖x‖² - 1/2 d(x, C)²`, expressed through `euclidean_distance_potential`, is
`y ↦ 1/2 ‖y‖² + (δ_ C) y`.
Original theorem: conjugate_function_quadratic_distance_eq_half_squared_norm_add_extendedIndicator.
Shared theorem: conjugate_euclideanDistancePotential_eq. -/
#check (_root_.conjugate_euclideanDistancePotential_eq :
  ∀ (C : Set E), C.Nonempty → IsClosed C → Convex ℝ C →
    conjugate_function_primal (fun x ↦ (euclidean_distance_potential C x : EReal)) =
      fun y ↦ (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y)

/- Pointwise form of Proposition 4.5 on the primal conjugate.
Original theorem:
conjugate_function_quadratic_distance_apply_eq_half_squared_norm_add_extendedIndicator.
Shared theorem: conjugate_euclideanDistancePotential_apply. -/
#check (_root_.conjugate_euclideanDistancePotential_apply :
  ∀ (C : Set E), C.Nonempty → IsClosed C → Convex ℝ C → ∀ (y : E),
    conjugate_function_primal (fun x ↦ (euclidean_distance_potential C x : EReal)) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y)

end
