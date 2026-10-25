module
public import ReasLib.Analysis.Normed.Lp.PiLp

open scoped BigOperators

universe u v

variable {ι : Type u} [Fintype ι] {E : ι → Type v}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/- Definition 1.37: the weighted L² norm on a finite dependent product. -/
#check (_root_.compositeWeightedL2Norm :
  (ι → Set.Ioi (0 : ℝ)) → (∀ i, E i) → ℝ)

/- Definition 1.37: square-root-weight rescaling to the canonical L² product. -/
#check (_root_.compositeWeightedL2LinearEquivToPiLp :
  (ι → Set.Ioi (0 : ℝ)) → ((∀ i, E i) ≃ₗ[ℝ] PiLp (2 : ENNReal) E))

/- Definition 1.37: the rescaled norm equals the weighted norm. -/
#check (_root_.norm_compositeWeightedL2LinearEquivToPiLp_eq :
  ∀ (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i),
    ‖compositeWeightedL2LinearEquivToPiLp ω u‖ = compositeWeightedL2Norm ω u)

omit [Fintype ι] in
/- Definition 1.37: the squared norm of each rescaled component, without a finiteness assumption. -/
#check (_root_.rescaledComponentNormSq :
  ∀ (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) (i : ι),
    ‖Real.sqrt (ω i : ℝ) • u i‖ ^ (2 : ℕ) = (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ))

/- Definition 1.37: the square root of the weighted sum of squared component norms. -/
#check (_root_.compositeWeightedL2Norm_def :
  ∀ (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i),
    compositeWeightedL2Norm ω u = √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)))

/- Definition 1.37: the weighted norm under inverse rescaling. -/
#check (_root_.compositeWeightedL2Norm_linearEquivToPiLp_symm_eq :
  ∀ (ω : ι → Set.Ioi (0 : ℝ)) (x : PiLp (2 : ENNReal) E),
    compositeWeightedL2Norm ω ((compositeWeightedL2LinearEquivToPiLp ω).symm x) = ‖x‖)

/- Definition 1.37: definiteness for strictly positive weights. -/
#check (_root_.compositeWeightedL2Norm_eq_zero_iff :
  ∀ (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i),
    compositeWeightedL2Norm ω u = 0 ↔ u = 0)
