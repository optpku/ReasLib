module

public import ReasLib.Analysis.Optimization.Lagrangian

universe u

section

variable {E : Type u} {m : ℕ}

/- Proposition 8.11: the dual function on the nonnegative multiplier orthant, extended by
bottom outside that orthant. -/
#check (_root_.dualFunction :
  Set E → (E → ℝ) → (E → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) → EReal)

/- Proposition 8.11: on the nonnegative orthant, the dual function is the infimum of the
Lagrangian over the primal set. -/
#check (_root_.dualFunction_eq_sInf_of_nonneg :
  ∀ (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)),
    (∀ i : Fin m, 0 ≤ lam i) →
    dualFunction X f g lam =
      sInf ((fun x : E ↦ ((f x + dotProduct lam (g x) : ℝ) : EReal)) '' X))

/- Proposition 8.11: the dual function is bottom outside the nonnegative orthant. -/
#check (_root_.dualFunction_eq_bot_of_not_nonneg :
  ∀ (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)),
    (¬ ∀ i : Fin m, 0 ≤ lam i) → dualFunction X f g lam = ⊥)

/- Proposition 8.11: the effective domain of the negative dual function is contained in the
nonnegative orthant. -/
#check (_root_.mem_effective_domain_neg_dualFunction_imp_nonneg :
  ∀ (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin m)),
    mu ∈ effective_domain (fun ν ↦ -dualFunction X f g ν) →
    ∀ i : Fin m, 0 ≤ mu i)

/- Proposition 8.11: a point of the primal set bounds the dual infimum from above. -/
#check (_root_.dualFunction_le_lagrangian_value_of_nonneg :
  ∀ (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin m)) {x : E},
    x ∈ X → (∀ i : Fin m, 0 ≤ mu i) →
    dualFunction X f g mu ≤ ((f x + dotProduct mu (g x) : ℝ) : EReal))

/- Proposition 8.11: an attaining primal point supplies a continuous-dual subgradient of the
negative dual function through its negative constraint vector. -/
#check (_root_.mem_strongDualSubdifferential_neg_dualFunction :
  ∀ (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) (xLambda : E),
    xLambda ∈ X →
    dualFunction X f g lam =
      ((f xLambda + dotProduct lam (g xLambda) : ℝ) : EReal) →
    InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin m)) (-(g xLambda)) ∈
      strongDualSubdifferential (fun μ ↦ -dualFunction X f g μ) lam)

end
