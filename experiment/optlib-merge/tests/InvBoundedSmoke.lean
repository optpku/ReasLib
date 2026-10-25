import ReasLib
import experiment.«optlib-merge».tests.InvBoundedRecovery
noncomputable section
open Function LinearMap ContinuousLinearMap
open scoped InnerProduct
open OptlibRecovery.InvBounded

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (hA : Injective A) :
    ∃ C > 0, ∀ x, ‖x‖ ≤ C*‖A x‖ := by
  obtain ⟨K,hK,hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  exact ⟨(K : ℝ), by exact_mod_cast hK, fun x => A.bound_of_antilipschitz hAnti x⟩

example : ∃ C > 0, ∀ x : (⊥ : Submodule ℝ ℝ), ‖x‖ ≤ C*‖(ContinuousLinearMap.id ℝ ((⊥ : Submodule ℝ ℝ))) x‖ :=
  inv_bounded₂ (ContinuousLinearMap.id ℝ ((⊥ : Submodule ℝ ℝ))) Function.injective_id

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
example (A : X →L[ℝ] Y) (hA : Injective A) : ker A.toLinearMap=⊥ := KerA_bot A hA

variable [CompleteSpace X] [CompleteSpace Y]
example (A : X →L[ℝ] Y) : ker A.toLinearMap=ker (A†.comp A).toLinearMap := KerA_eq_KerA'A A
example (A : X →L[ℝ] Y) (hA : Injective A) : Injective (A†.comp A) := A'A_inj A hA
example [FiniteDimensional ℝ X] (A : X →L[ℝ] Y) (hA : Injective A) : Surjective (A†.comp A) := A'A_Sur A hA
example (A : X →L[ℝ] Y) : ∃ C > 0, ∀ x, ‖(A†.comp A) x‖ ≤ C*‖A x‖ := inv_bounded₂' A

-- This is the exact norm-bound use of both ADMM error sequences, with a common constant.
example [FiniteDimensional ℝ X] (A : X →L[ℝ] Y) (hA : Injective A) (e₁ e₂ : ℕ → X) :
    ∃ C > 0, (∀ n, ‖e₁ n‖ ≤ C*‖A (e₁ n)‖) ∧ (∀ n, ‖e₂ n‖ ≤ C*‖A (e₂ n)‖) := by
  obtain ⟨C,hC,h⟩ := inv_bounded₂ A hA
  exact ⟨C,hC,fun n=>h (e₁ n),fun n=>h (e₂ n)⟩
