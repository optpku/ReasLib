module

public import ReasLib.Analysis.Calculus.LinearizationDefect

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Remark 10.17. The first-order linearization defect at an interior effective-domain base point. -/
#check (_root_.prox_gradient_linearization_defect :
  (f : E → EReal) → (x : E) → (y : interior (effective_domain f)) → EReal)

/- Remark 10.17. Evaluating the first-order linearization defect gives its defining expression. -/
#check (_root_.prox_gradient_linearization_defect_eq :
  ∀ (f : E → EReal) (x : E) (y : interior (effective_domain f)),
    ℓ[f, x, y] =
      f x - f (y : E) -
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal))

end

end
