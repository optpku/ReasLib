module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import ReasLib.Analysis.Calculus.Clairaut

@[expose] public section
section Chap06
section Section05

/-- Definition 6.12 (Twice continuous differentiability): let `E ⊆ ℝⁿ` be open and
`f : ℝⁿ → ℝᵐ`. The map `f` is twice continuously differentiable (class `C²`) on `E`
when it is continuously differentiable on `E` and each first-order partial derivative
map is continuously differentiable on `E`. We encode this with the openness
hypothesis together with `ContDiffOn ℝ 2 f E`. -/
def IsTwiceContinuouslyDifferentiableOn
    {n m : ℕ}
    (E : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  IsOpen E ∧ ContDiffOn ℝ 2 f E

/- Theorem 6.5: if `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` is of class
`C²` on an open set `E`, then at every `x₀ ∈ E` mixed second directional derivatives within
`E` exist and commute, componentwise and as vectors. -/
#check (clairaut_mixed_partials_within : {n m : ℕ} → {E : Set (EuclideanSpace ℝ (Fin n))} → {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} → (hE : IsOpen E) → (hf : ContDiffOn ℝ 2 f E) → ∀ ⦃x₀ : EuclideanSpace ℝ (Fin n)⦄, x₀ ∈ E → ∀ i j : Fin n, DifferentiableWithinAt ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single i (1 : ℝ))) E x₀ ∧ DifferentiableWithinAt ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single j (1 : ℝ))) E x₀ ∧ (∀ ℓ : Fin m, (fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single i (1 : ℝ))) E x₀ (EuclideanSpace.single j (1 : ℝ))) ℓ = (fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single j (1 : ℝ))) E x₀ (EuclideanSpace.single i (1 : ℝ))) ℓ) ∧ fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single i (1 : ℝ))) E x₀ (EuclideanSpace.single j (1 : ℝ)) = fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single j (1 : ℝ))) E x₀ (EuclideanSpace.single i (1 : ℝ)))

end Section05
end Chap06
end
