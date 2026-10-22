module

public import ReasLib.Analysis.Optimization.ADMM
public import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2

@[expose] public section

universe u v w

section

variable {X : Type u} {Z : Type v} {Y : Type w}

/- Textbook notation for the ADMM primal objective `H`. -/
notation "H[" h₁ ", " h₂ "]" => admm_objective h₁ h₂

#check (_root_.admm_objective : (X → EReal) → (Z → EReal) → X × Z → EReal)

/- Definition 15.1: evaluating the two-block objective at a pair gives the sum of the
component objective values. -/
#check (_root_.admm_objective_apply :
  ∀ (h₁ : X → EReal) (h₂ : Z → EReal) (x : X) (z : Z),
    H[h₁, h₂] (x, z) = h₁ x + h₂ z)

end

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable {𝕜 : Type*} [Semiring 𝕜]
variable [AddCommMonoid X] [Module 𝕜 X]
variable [AddCommMonoid Z] [Module 𝕜 Z]
variable [AddCommMonoid Y] [Module 𝕜 Y]

#check (_root_.admm_feasible_set :
  (X →ₗ[𝕜] Y) → (Z →ₗ[𝕜] Y) → Y → Set (X × Z))

#check (_root_.mem_admm_feasible_set :
  ∀ (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) (x : X) (z : Z),
    (x, z) ∈ admm_feasible_set A B c ↔ A x + B z = c)

/- Textbook notation for the ADMM primal optimal value `H_opt`. -/
notation "H_opt[" h₁ ", " h₂ "; " A ", " B ", " c "]" =>
  admm_problem_value h₁ h₂ A B c

#check (_root_.admm_problem_value :
  (X → EReal) → (Z → EReal) → (X →ₗ[𝕜] Y) → (Z →ₗ[𝕜] Y) → Y → EReal)

#check (_root_.admm_problem_value_eq_sInf :
  ∀ (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y),
    H_opt[h₁, h₂; A, B, c] =
      sInf (Set.range (constrained_problem_objective
        (H[h₁, h₂]) (admm_feasible_set A B c))))

end

section

variable {X : Type u} {Z : Type v}
variable [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
variable [TopologicalSpace Z] [AddCommMonoid Z] [Module ℝ Z]

#check (_root_.IsADMMConvexObjectivePair : (X → EReal) → (Z → EReal) → Prop)

end
