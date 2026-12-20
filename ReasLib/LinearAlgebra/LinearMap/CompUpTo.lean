/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.Algebra.Module.LinearMap.End

set_option autoImplicit false

variable {R} [CommRing R]

/-- For linear maps L_i : M_i → M_{i+1}, the composite L_{j−1} ∘ ⋯ ∘ L_0 : M_0 → M_j; the
identity for j = 0. -/
def compUpTo {M : ℕ → _} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (L : ∀ j, M j →ₗ[R] M (j + 1)) : ∀ j, M 0 →ₗ[R] M j | 0 => .id | j + 1 => L j ∘ₗ compUpTo L j
