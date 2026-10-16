import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_92fd7c78b7d1c0be26d92c7d



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open Matrix
open scoped Matrix

section

variable {m n : ℕ}

/- Algorithm 8.8 is `source-facing`: the textbook specializes the alternating projection idea to
the feasibility problem `A x = b`, `x ≥ 0`, and writes the affine projection step in the explicit
matrix form `x - Aᵀ (A Aᵀ)⁻¹ (A x - b)`. The canonical owners already present in the project for
the two pieces of the update are the nonnegative orthant `Set.Ici (0 : Fin n → ℝ)` and the
coordinatewise positive part `x⁺`. Because the displayed recursion itself is the mathematical
content of the item, the public API records that specialized iterate sequence directly. -/

-- Proof sketch: the positive part is the pointwise supremum `x ⊔ 0`, so every coordinate of `x⁺`
-- is nonnegative and hence `x⁺` belongs to the orthant `Set.Ici 0`.
/-  The coordinatewise positive part of a real vector lies in the nonnegative orthant. -/

theorem recovered_0 (x : Fin n → ℝ) :
    x⁺ ∈ Set.Ici (0 : Fin n → ℝ) := by
  first
  | exact _root_.posPart_mem_nonnegative_orthant
  | solve | apply _root_.posPart_mem_nonnegative_orthant <;> assumption

#print axioms recovered_0

def recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) [Invertible (A * A.transpose)] (b : Fin m → ℝ)
    (x0 : Set.Ici (0 : Fin n → ℝ)) : ℕ → Set.Ici (0 : Fin n → ℝ)
  | 0 => x0
  | k + 1 =>
      let xk := nonnegative_affine_feasibility_method A b x0 k
      ⟨((xk : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (xk : Fin n → ℝ) - b)))⁺,
        posPart_mem_nonnegative_orthant
          ((xk : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (xk : Fin n → ℝ) - b)))⟩


example : @recovered_1 = @_root_.nonnegative_affine_feasibility_method := by
  funext m n A instInv b x0 k
  cases k <;> rfl
#print axioms recovered_1
section

variable (A : Matrix (Fin m) (Fin n) ℝ) [Invertible (A * A.transpose)] (b : Fin m → ℝ)
variable (x0 : Set.Ici (0 : Fin n → ℝ))

local notation "x[" k "]" => nonnegative_affine_feasibility_method A b x0 k

-- Proof sketch: unfold the recursive definition of `nonnegative_affine_feasibility_method` at
-- `0`.
/-  The nonnegative affine-feasibility sequence starts at the prescribed initial point. -/

theorem recovered_2 :
    x[0] = x0 := by
  first
  | exact _root_.nonnegative_affine_feasibility_method_zero
  | solve | apply _root_.nonnegative_affine_feasibility_method_zero <;> assumption

#print axioms recovered_2

theorem recovered_3 (k : ℕ) :
    (x[k + 1] : Fin n → ℝ) =
      ((x[k] : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (x[k] : Fin n → ℝ) - b)))⁺ := by
  first
  | exact _root_.nonnegative_affine_feasibility_method_succ
  | solve | apply _root_.nonnegative_affine_feasibility_method_succ <;> assumption

#print axioms recovered_3
end

end


end


end Recovery_F_92fd7c78b7d1c0be26d92c7d
