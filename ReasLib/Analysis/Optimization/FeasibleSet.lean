module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

@[expose] public section

universe u v

section

variable {E : Type u} {m : ℕ}

/-- The feasible set of the inequality-constrained problem cut out by the family `g`. -/
def inequality_feasible_set (g : Fin m → E → ℝ) : Set E :=
  {x | ∀ i, g i x ≤ 0}

variable {g : Fin m → E → ℝ}

/-- Membership in `inequality_feasible_set g` means satisfying every inequality constraint
`g i x ≤ 0`. -/
@[simp] theorem mem_inequality_feasible_set {x : E} :
    x ∈ inequality_feasible_set g ↔ ∀ i, g i x ≤ 0 :=
  Iff.rfl

end

noncomputable section

variable {n p : ℕ}

/-- The polyhedral feasible set consists of the Euclidean vectors satisfying the matrix
inequality `A x ≤ b`. -/
def polyhedral_projection_feasible_set
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  inequality_feasible_set (fun i x ↦ A.toEuclideanLin x i - b i)

/-- Membership in the polyhedral feasible set means satisfying every row inequality
`A x ≤ b`. -/
@[simp] theorem mem_polyhedral_projection_feasible_set
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedral_projection_feasible_set A b ↔
      ∀ i : Fin p, A.toEuclideanLin x i ≤ b i := by
  constructor
  · intro hx i
    exact sub_nonpos.mp (show A.toEuclideanLin x i - b i ≤ 0 from hx i)
  · intro hx i
    exact sub_nonpos.mpr (hx i)

/-- The polyhedral feasible set is exactly the set of Euclidean vectors satisfying every row
inequality `A x ≤ b`. -/
theorem polyhedral_projection_feasible_set_eq_setOf
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_feasible_set A b =
      {x | ∀ i : Fin p, A.toEuclideanLin x i ≤ b i} := by
  -- Extensionality reduces the set equality to the rowwise membership characterization.
  ext x
  simp [mem_polyhedral_projection_feasible_set]

end

section

variable {E : Type u}

/-- The feasible set is the intersection of an ambient set with the set satisfying every
nonpositive inequality constraint. -/
def dual_projected_subgradient_feasible_set {m : ℕ}
    (X : Set E) (g : Fin m → E → ℝ) : Set E :=
  X ∩ inequality_feasible_set g

/-- Membership in the feasible set means belonging to the ambient set and satisfying every
inequality constraint. -/
@[simp] theorem mem_dual_projected_subgradient_feasible_set {m : ℕ}
    {X : Set E} {g : Fin m → E → ℝ} {x : E} :
    x ∈ dual_projected_subgradient_feasible_set X g ↔ x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0 := by
  rfl

/-- A point of the ambient set at which every constraint vanishes belongs to the
inequality-constrained feasible set. -/
lemma constraint_eq_zero_mem_dual_projected_subgradient_feasible_set
    {m : ℕ} {X : Set E} {g : Fin m → E → ℝ} {xBar : E}
    (hxBar : xBar ∈ X) (hzero : ∀ i : Fin m, g i xBar = 0) :
    xBar ∈ dual_projected_subgradient_feasible_set X g := by
  -- Rewriting feasible-set membership reduces feasibility to the ambient membership and the
  -- coordinatewise inequalities.
  rw [mem_dual_projected_subgradient_feasible_set]
  refine ⟨hxBar, ?_⟩
  intro i
  simp [hzero i]

variable {α : Type v} [Preorder α]

/-- A point is feasible and minimizes an objective on the inequality-constrained feasible set
exactly when it belongs to the ambient set, satisfies every inequality constraint, and has no
larger objective value than any point satisfying those same conditions. -/
theorem isMinOn_dual_projected_subgradient_feasible_set_iff
    {m : ℕ} {f : E → α} {X : Set E} {g : Fin m → E → ℝ} {x : E} :
    x ∈ dual_projected_subgradient_feasible_set X g ∧
      IsMinOn f (dual_projected_subgradient_feasible_set X g) x ↔
      x ∈ X ∧
        (∀ i : Fin m, g i x ≤ 0) ∧
        ∀ y, y ∈ X → (∀ i : Fin m, g i y ≤ 0) → f x ≤ f y := by
  constructor
  · rintro ⟨hx, hmin⟩
    rcases (mem_dual_projected_subgradient_feasible_set.mp hx) with ⟨hxX, hxg⟩
    rw [isMinOn_iff] at hmin
    refine ⟨hxX, hxg, ?_⟩
    intro y hyX hyg
    exact hmin y <| mem_dual_projected_subgradient_feasible_set.mpr ⟨hyX, hyg⟩
  · rintro ⟨hxX, hxg, hmin⟩
    refine ⟨mem_dual_projected_subgradient_feasible_set.mpr ⟨hxX, hxg⟩, ?_⟩
    rw [isMinOn_iff]
    intro y hy
    rcases (mem_dual_projected_subgradient_feasible_set.mp hy) with ⟨hyX, hyg⟩
    exact hmin y hyX hyg

end

section

open Matrix

variable {m n : ℕ}

/-- The feasible set of a linear program on the standard simplex consists of the vectors
satisfying the coordinatewise linear inequality `A *ᵥ x ≤ b`. -/
def simplex_linear_program_feasible_set
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ x ∈ stdSimplex ℝ (Fin n)}

/-- Membership in the simplex-constrained feasible set means satisfying the matrix inequality
and belonging to the standard simplex. -/
@[simp] theorem mem_simplex_linear_program_feasible_set
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ↔
      A *ᵥ x ≤ b ∧ x ∈ stdSimplex ℝ (Fin n) := by
  rfl

/-- A vector is feasible and minimizes the linear objective on the simplex-constrained feasible
set exactly when it satisfies both constraints and has no larger objective value than every
vector satisfying those constraints. -/
theorem isMinOn_simplex_linear_program_feasible_set_iff
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ∧
      IsMinOn (fun y ↦ c ⬝ᵥ y) (simplex_linear_program_feasible_set A b) x ↔
      A *ᵥ x ≤ b ∧
        x ∈ stdSimplex ℝ (Fin n) ∧
        ∀ y, A *ᵥ y ≤ b → y ∈ stdSimplex ℝ (Fin n) → c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  rw [isMinOn_iff]
  simp [mem_simplex_linear_program_feasible_set, and_assoc]

end
