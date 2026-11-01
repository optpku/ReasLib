module

public import ReasLib.Optimization.Algorithms.Feasibility.NonnegativeAffineFeasibility

open Matrix
open scoped Matrix

variable {m n : ℕ}

#check (posPart_nonneg : ∀ x : Fin n → ℝ, x⁺ ∈ Set.Ici (0 : Fin n → ℝ))

/- Algorithm 8.8: given a real matrix `A` with `A Aᵀ` invertible, a right-hand side `b`, and an
initial point `x0` in the nonnegative orthant, the sequence starts at `x0` and uses the full update
`x^{k+1} = [x^k - Aᵀ (A Aᵀ)⁻¹ (A x^k - b)]_+`, where `[·]_+` is coordinatewise positive part.
This specializes alternating projections to the feasibility problem `A x = b`, `x ≥ 0`. -/
#check (nonnegative_affine_feasibility_method :
  (A : Matrix (Fin m) (Fin n) ℝ) → [Invertible (A * A.transpose)] →
    (Fin m → ℝ) → Set.Ici (0 : Fin n → ℝ) → ℕ → Set.Ici (0 : Fin n → ℝ))

variable (A : Matrix (Fin m) (Fin n) ℝ) [Invertible (A * A.transpose)] (b : Fin m → ℝ)
variable (x0 : Set.Ici (0 : Fin n → ℝ))

#check (nonnegative_affine_feasibility_method_zero A b x0 :
  nonnegative_affine_feasibility_method A b x0 0 = x0)

#check (nonnegative_affine_feasibility_method_succ A b x0 :
  ∀ k : ℕ, (nonnegative_affine_feasibility_method A b x0 (k + 1) : Fin n → ℝ) =
    ((nonnegative_affine_feasibility_method A b x0 k : Fin n → ℝ) -
      Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ
        (A *ᵥ (nonnegative_affine_feasibility_method A b x0 k : Fin n → ℝ) - b)))⁺)
