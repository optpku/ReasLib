module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open WithLp (toLp)

universe u

section

variable {E : Type u} {m : ℕ}

/-- The finite family of real-valued constraints `g i x` assembled into a Euclidean-valued map. -/
def dual_constraint_vector (g : Fin m → E → ℝ) : E → EuclideanSpace ℝ (Fin m) :=
  fun x ↦ toLp 2 (fun i ↦ g i x)

/-- Evaluating `dual_constraint_vector g x` at coordinate `i` returns `g i x`. -/
@[simp] theorem dual_constraint_vector_apply
    (g : Fin m → E → ℝ) (x : E) (i : Fin m) :
    dual_constraint_vector g x i = g i x := by
  simp [dual_constraint_vector]

/-- The constraint vector `g(x)` in the Euclidean multiplier space `ℝ^m`. -/
abbrev dual_projected_subgradient_constraint_vector
    (g : Fin m → E → ℝ) (x : E) : EuclideanSpace ℝ (Fin m) :=
  dual_constraint_vector g x

/-- Evaluating the Euclidean constraint vector at `i` returns the constraint value `g i x`. -/
@[simp] theorem dual_projected_subgradient_constraint_vector_apply
    (g : Fin m → E → ℝ) (x : E) (i : Fin m) :
    dual_projected_subgradient_constraint_vector g x i = g i x :=
  dual_constraint_vector_apply g x i

end

end
