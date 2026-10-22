module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Analysis.Convex.ConstrainedFunction
public import ReasLib.Data.EReal.Function

@[expose] public section

open Matrix

noncomputable section

section

variable {n l : ℕ}

/-- The convex hull of a finite family of points in a real coordinate space. -/
def polytope_quadratic_feasible_set (a : Fin l → (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range a)

/-- The quadratic objective `x ↦ (1 / 2) xᵀ Q x + bᵀ x` associated to a real matrix and linear term. -/
abbrev polytope_quadratic_objective
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  quadratic_affine_function Q b 0

/-- Evaluating the quadratic objective gives `(1 / 2) xᵀ Q x + bᵀ x`. -/
@[simp] theorem polytope_quadratic_objective_apply
    (Q : Matrix (Fin n) (Fin n) ℝ) (b x : (Fin n → ℝ)) :
    polytope_quadratic_objective Q b x =
      (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) + dotProduct b x := by
  simp [polytope_quadratic_objective]

/-- The extended-real quadratic objective restricted to the convex hull of a finite family,
with value `⊤` outside that hull. -/
abbrev polytope_quadratic_problem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) : (Fin n → ℝ) → EReal :=
  constrained_problem_objective
    (polytope_quadratic_objective Q b).toEReal
    (polytope_quadratic_feasible_set a)

/-- On the finite convex hull, the constrained quadratic objective equals the real quadratic
objective coerced to the extended reals. -/
@[simp] theorem polytope_quadratic_problem_of_mem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) {x : (Fin n → ℝ)}
    (hx : x ∈ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = polytope_quadratic_objective Q b x := by
  simpa [polytope_quadratic_problem] using
    constrained_problem_objective_of_mem (polytope_quadratic_objective Q b).toEReal hx

/-- Outside the finite convex hull, the constrained quadratic objective takes the value `⊤`. -/
@[simp] theorem polytope_quadratic_problem_of_not_mem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) {x : (Fin n → ℝ)}
    (hx : x ∉ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = ⊤ := by
  simpa [polytope_quadratic_problem] using
    constrained_problem_objective_of_not_mem (polytope_quadratic_objective Q b).toEReal hx

/-- The extended-real optimal value of a quadratic objective on a finite convex hull, defined
as the infimum of the range of its constrained objective. -/
def polytope_quadratic_optimal_value
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) : EReal :=
  sInf (Set.range (polytope_quadratic_problem Q b a))

/-- The optimal value equals the extended-real infimum of the range of the constrained
quadratic objective. -/
theorem polytope_quadratic_optimal_value_eq_sInf
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) :
    polytope_quadratic_optimal_value Q b a =
      sInf (Set.range (polytope_quadratic_problem Q b a)) :=
  rfl

end
