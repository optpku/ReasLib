module

public import ReasLib.Analysis.Optimization.Lagrangian
public import ReasLib.Optimization.Duality.Lagrangian

universe u

section

variable {E : Type u} {m : ℕ}
variable (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))

#check (_root_.lagrangian : (E → ℝ) → (E → EuclideanSpace ℝ (Fin m)) →
  EuclideanSpace ℝ (Fin m) → E → ℝ)

/- Definition 3.4: The Lagrangian is the objective value plus the Euclidean pairing of the
multiplier with the constraint vector, L(λ, x) = f(x) + λᵀ g(x). -/
#check (_root_.lagrangian_apply f g : ∀ (multiplier : EuclideanSpace ℝ (Fin m)) (x : E),
  lagrangian f g multiplier x = f x + dotProduct multiplier (g x))

/- The dual objective is the unrestricted extended-real infimum of the Lagrangian over X;
nonnegativity of multipliers is imposed separately in the dual effective domain. -/
#check (_root_.lagrangian_dual_objective : Set E → (E → ℝ) →
  (E → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) → EReal)

#check (_root_.lagrangian_dual_objective_eq_sInf X f g :
  ∀ (multiplier : EuclideanSpace ℝ (Fin m)),
    lagrangian_dual_objective X f g multiplier =
      sInf ((fun x : E ↦ (lagrangian f g multiplier x : EReal)) '' X))

/- The dual effective domain consists of the coordinatewise nonnegative multipliers in the
effective domain of the negated dual objective. It excludes a dual value of -∞, while allowing
+∞, including the infimum over an empty set. -/
#check (_root_.lagrangian_dual_effective_domain : Set E → (E → ℝ) →
  (E → EuclideanSpace ℝ (Fin m)) → Set (EuclideanSpace ℝ (Fin m)))

#check (_root_.mem_lagrangian_dual_effective_domain X f g :
  ∀ (multiplier : EuclideanSpace ℝ (Fin m)),
    multiplier ∈ lagrangian_dual_effective_domain X f g ↔
      (∀ i : Fin m, 0 ≤ multiplier i) ∧ ⊥ < lagrangian_dual_objective X f g multiplier)

end
