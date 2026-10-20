module

public import ReasLib.Analysis.Matrix.TraceRepresentation

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

variable {m n k : ℕ}

#check (matrixTraceRepresentation :
  ∀ (A : Fin k → Matrix (Fin m) (Fin n) ℝ),
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k))

#check (matrixTraceRepresentation_apply :
  ∀ (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin k),
    matrixTraceRepresentation A X i = Matrix.trace ((A i)ᵀ * X))

#check (eq_matrixTraceRepresentation :
  ∀ {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X)),
    𝒜 = matrixTraceRepresentation A)

#check (matrixTraceRepresentation_adjoint :
  ∀ (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)),
    ⟪matrixTraceRepresentation A X, y⟫ =
      Matrix.trace (((∑ i, y i • A i)ᵀ) * X))

#check (matrixTraceRepresentation_adjoint_eq :
  ∀ (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)),
    (matrixTraceRepresentation A).adjoint y = ∑ i, y i • A i)

/- Proposition 1.13: if a real linear map is given coordinatewise by matrix trace pairings,
then the vector-weighted sum of the representing matrices satisfies its Euclidean–Frobenius
adjoint identity. -/
#check (matrix_trace_representation_adjoint :
  ∀ {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)),
    ⟪𝒜 X, y⟫ = Matrix.trace (((∑ i, y i • A i)ᵀ) * X))

#check (matrix_trace_representation_adjoint_spec :
  ∀ {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)),
    ∑ i, (𝒜 X) i * y i = Matrix.trace (((∑ i, y i • A i)ᵀ) * X))

#check (matrix_trace_representation_adjoint_eq :
  ∀ {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (y : EuclideanSpace ℝ (Fin k)),
    𝒜.adjoint y = ∑ i, y i • A i)
