/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Permutation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Algebraic.Tensor
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Laplacian.Rough

/-! # Slot symmetries and the rough Laplacian of a curvature tensor -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle Geometry.Curvature Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M] [T2Space M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {Idx : Type*} [Fintype Idx] {x : M}

/-- Contracting the two derivative slots of a Hessian with arbitrary
coefficients preserves all permutation identities of the original field. -/
theorem TotalNabla0SRealizes.sum_permute_metricTrace_eq_zero {s : ℕ}
    {A : Tensor0SField (I := I) (M := M) (n := ∞) s}
    {B : Tensor0SField (I := I) (M := M) (n := ∞) (s + 1)}
    {C : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2)}
    (h : TotalNabla0SRealizes (I := I) s cov A B)
    (h' : TotalNabla0SRealizes (I := I) (s + 1) cov B C)
    (basis : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ)
    {ι : Type*} [Fintype ι] (σ : ι → Equiv.Perm (Fin s)) (c : ι → ℝ)
    (hA : ∀ (p : M) (v : Fin s → TangentSpace I p), ∑ k, c k * A p (v ∘ σ k) = 0)
    (slots : Fin s → TangentSpace I x) :
    ∑ k, c k * metricTrace0S2TensorInBasis (I := I) basis gInv (C x) (slots ∘ σ k) = 0 := by
  simp only [metricTrace0S2TensorInBasis_apply, metricTrace0S2InBasis, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [mul_left_comm (c _) (gInv i j), ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (h.sum_permute_second_eq_zero h' σ c hA x (basis i) (basis j) slots)

/-- The rough Laplacian of any field of algebraic curvature tensors is
again an algebraic curvature tensor. Neither a metric connection nor a
specific choice of basis or trace coefficients is required. -/
theorem TotalNabla0SRealizes.metricTrace_mem_algebraicCurvatureTensorSubmodule
    {A : Tensor0SField (I := I) (M := M) (n := ∞) 4}
    {B : Tensor0SField (I := I) (M := M) (n := ∞) 5}
    {C : Tensor0SField (I := I) (M := M) (n := ∞) 6}
    (h : TotalNabla0SRealizes (I := I) 4 cov A B)
    (h' : TotalNabla0SRealizes (I := I) 5 cov B C)
    (hA : ∀ p, A p ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) p)
    (basis : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ) :
    metricTrace0S2TensorInBasis (I := I) basis gInv (C x) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  let R := metricTrace0S2TensorInBasis (I := I) basis gInv (C x)
  have transfer {n : ℕ} (σ : Fin n → Equiv.Perm (Fin 4))
      (hσ : ∀ (p : M) (X Y Z W : TangentSpace I p), ∑ k, A p (vec4 X Y Z W ∘ σ k) = 0)
      (X Y Z W : TangentSpace I x) : ∑ k, R (vec4 X Y Z W ∘ σ k) = 0 := by
    have hz (p : M) (v : Fin 4 → TangentSpace I p) : ∑ k, (1 : ℝ) * A p (v ∘ σ k) = 0 := by
      have hv : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
        funext i
        fin_cases i <;> rfl
      rw [← hv]
      simpa only [one_mul] using hσ p (v 0) (v 1) (v 2) (v 3)
    simpa only [one_mul] using h.sum_permute_metricTrace_eq_zero h' basis gInv σ
      (fun _ => 1) hz (vec4 X Y Z W)
  have hform (p : M) := mem_algebraicCurvatureTensorSubmodule.mp (hA p)
  have first {p : M} (X Y Z W : TangentSpace I p) :
      vec4 X Y Z W ∘ Equiv.swap 0 1 = vec4 Y X Z W := by
    funext i
    fin_cases i <;> rfl
  have last {p : M} (X Y Z W : TangentSpace I p) :
      vec4 X Y Z W ∘ Equiv.swap 2 3 = vec4 X Y W Z := by
    funext i
    fin_cases i <;> rfl
  let cycle : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcycle {p : M} (X Y Z W : TangentSpace I p) :
      vec4 X Y Z W ∘ cycle = vec4 Y Z X W := by
    funext i
    fin_cases i <;> rfl
  have hcycle' {p : M} (X Y Z W : TangentSpace I p) :
      vec4 X Y Z W ∘ cycle ∘ cycle = vec4 Z X Y W := by
    rw [← Function.comp_assoc, hcycle, hcycle]
  rw [mem_algebraicCurvatureTensorSubmodule_iff_symmetries]
  refine ⟨?_, ?_, ?_⟩
  · have ht := transfer ![1, Equiv.swap 0 1]
    simp [Fin.sum_univ_two, first, add_eq_zero_iff_eq_neg] at ht
    exact ht (fun p => (hform p).anti_first)
  · have ht := transfer ![1, Equiv.swap 2 3]
    simp [Fin.sum_univ_two, last, add_eq_zero_iff_eq_neg] at ht
    exact ht (fun p => (hform p).anti_last)
  · have ht := transfer ![1, cycle, cycle * cycle]
    simp [Fin.sum_univ_three, hcycle, hcycle'] at ht
    exact ht (fun p => (hform p).bianchi)

end DifferentialGeometry.Tensor0SBundle
