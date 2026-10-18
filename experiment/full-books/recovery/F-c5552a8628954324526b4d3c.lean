import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c5552a8628954324526b4d3c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open Matrix
open scoped Pointwise

section

variable {ι κ : Type*} [Fintype κ]

/-  The affine feasible set cut out by the linear equations `B x = b`, viewed as the fiber of the
matrix linear map over `b`. -/

def recovered_0 (B : Matrix ι κ ℝ) (b : ι → ℝ) : Set (κ → ℝ) :=
  B.mulVecLin ⁻¹' {b}

/-  Membership in `affine_linear_constraint_set B b` means satisfying the linear system
`B x = b`. -/

example : @recovered_0 = @_root_.affine_linear_constraint_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (B : Matrix ι κ ℝ) (b : ι → ℝ) (x : κ → ℝ) :
    x ∈ affine_linear_constraint_set B b ↔ B *ᵥ x = b := by
  first
  | exact _root_.mem_affine_linear_constraint_set
  | exact _root_.mem_affine_linear_constraint_set (B := B) (b := b) (x := x)
  | solve | apply _root_.mem_affine_linear_constraint_set <;> assumption

#print axioms recovered_1

def recovered_2 (B : Matrix ι κ ℝ) : Set (κ → ℝ) :=
  LinearMap.ker B.mulVecLin

/-  Membership in `homogeneous_linear_constraint_set B` means solving the homogeneous system
`B x = 0`. -/

example : @recovered_2 = @_root_.homogeneous_linear_constraint_set := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (B : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ∈ homogeneous_linear_constraint_set B ↔ B *ᵥ x = 0 := by
  first
  | exact _root_.mem_homogeneous_linear_constraint_set
  | exact _root_.mem_homogeneous_linear_constraint_set (B := B) (x := x)
  | solve | apply _root_.mem_homogeneous_linear_constraint_set <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (B : Matrix ι κ ℝ) (b : ι → ℝ) (x₀ : κ → ℝ)
    (hx₀ : x₀ ∈ affine_linear_constraint_set B b) :
    affine_linear_constraint_set B b =
      ({x₀} : Set (κ → ℝ)) + homogeneous_linear_constraint_set B := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.affineLinearConstraintSet_eq_singleton_add_homogeneous")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.affineLinearConstraintSet_eq_singleton_add_homogeneous") (B := B) (b := b) (x₀ := x₀) (hx₀ := hx₀)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.affineLinearConstraintSet_eq_singleton_add_homogeneous") <;> assumption

#print axioms recovered_4
omit [Fintype κ] in
/-  Helper for Example 2.8: the support function of a singleton is evaluation at its unique
point. -/

private theorem recovered_5 (x₀ : κ → ℝ) :
    support_function ({x₀} : Set (κ → ℝ)) = fun y ↦ (y x₀ : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.supportFunction_singleton_eq_eval")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.supportFunction_singleton_eq_eval") (x₀ := x₀)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.supportFunction_singleton_eq_eval") <;> assumption

#print axioms recovered_5

theorem recovered_6
    (B : Matrix ι κ ℝ) (b : ι → ℝ) (x₀ : κ → ℝ)
    (hx₀ : x₀ ∈ affine_linear_constraint_set B b) :
    support_function (affine_linear_constraint_set B b) =
      fun y ↦ (y x₀ : EReal) + support_function (homogeneous_linear_constraint_set B) y := by
  first
  | exact _root_.support_affine_linear_constraint_set_eq_eval_add_homogeneous
  | exact _root_.support_affine_linear_constraint_set_eq_eval_add_homogeneous (B := B) (b := b) (x₀ := x₀) (hx₀ := hx₀)
  | solve | apply _root_.support_affine_linear_constraint_set_eq_eval_add_homogeneous <;> assumption

#print axioms recovered_6
end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]


local instance recovered_7 : DecidableEq ι := Classical.decEq ι

example : @recovered_7 = @_root_.instDecidableEqι := rfl
#print axioms recovered_7

local instance recovered_8 : DecidableEq κ := Classical.decEq κ

/-  The dual-space realization of `Range(Bᵀ)` under the canonical dot-product equivalence
`ℝⁿ ≃ (ℝⁿ)*`, obtained from the range of the transpose matrix linear map. -/

example : @recovered_8 = @_root_.instDecidableEqκ := rfl
#print axioms recovered_8

def recovered_9 (B : Matrix ι κ ℝ) : Set (Module.Dual ℝ (κ → ℝ)) :=
  dotProductEquiv ℝ κ '' (LinearMap.range Bᵀ.mulVecLin : Set (κ → ℝ))

/-  A dual vector lies in `transpose_range_dual B` exactly when it is represented by `Bᵀ *ᵥ z` for
some `z`. -/

example : @recovered_9 = @_root_.transpose_range_dual := rfl
#print axioms recovered_9

@[simp] theorem recovered_10
    (B : Matrix ι κ ℝ) (y : Module.Dual ℝ (κ → ℝ)) :
    y ∈ transpose_range_dual B ↔ ∃ z : ι → ℝ, dotProductEquiv ℝ κ (Bᵀ *ᵥ z) = y := by
  first
  | exact _root_.mem_transpose_range_dual
  | exact _root_.mem_transpose_range_dual (B := B) (y := y)
  | solve | apply _root_.mem_transpose_range_dual <;> assumption

#print axioms recovered_10

@[simp] theorem recovered_11 (B : Matrix ι κ ℝ) :
    transpose_range_dual B =
      Set.range (((dotProductEquiv ℝ κ).toLinearMap).comp Bᵀ.mulVecLin) := by
  first
  | exact _root_.transpose_range_dual_eq_set_range
  | exact _root_.transpose_range_dual_eq_set_range (B := B)
  | solve | apply _root_.transpose_range_dual_eq_set_range <;> assumption

#print axioms recovered_11

private theorem recovered_12
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) :
    polar_cone (W : Set E) = W.dualAnnihilator := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.polarCone_coeSubmodule_eq_dualAnnihilator")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.polarCone_coeSubmodule_eq_dualAnnihilator") (E := E) (W := W)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.polarCone_coeSubmodule_eq_dualAnnihilator") <;> assumption

#print axioms recovered_12

private theorem recovered_13
    (B : Matrix ι κ ℝ) (z : ι → ℝ) :
    B.mulVecLin.dualMap (dotProductEquiv ℝ ι z) =
      dotProductEquiv ℝ κ (Bᵀ *ᵥ z) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.mulVecLin_dualMap_apply_dotProductEquiv")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.mulVecLin_dualMap_apply_dotProductEquiv") (B := B) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.mulVecLin_dualMap_apply_dotProductEquiv") <;> assumption

#print axioms recovered_13

private theorem recovered_14
    (B : Matrix ι κ ℝ) :
    (LinearMap.range B.mulVecLin.dualMap : Set (Module.Dual ℝ (κ → ℝ))) =
      transpose_range_dual B := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.range_mulVecLinDualMap_eq_transposeRangeDual")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.range_mulVecLinDualMap_eq_transposeRangeDual") (B := B)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_8.0.range_mulVecLinDualMap_eq_transposeRangeDual") <;> assumption

#print axioms recovered_14

theorem recovered_15
    (B : Matrix ι κ ℝ) :
    polar_cone (homogeneous_linear_constraint_set B) = transpose_range_dual B := by
  first
  | exact _root_.polar_cone_homogeneous_linear_constraint_set_eq_transpose_range_dual
  | exact _root_.polar_cone_homogeneous_linear_constraint_set_eq_transpose_range_dual (B := B)
  | solve | apply _root_.polar_cone_homogeneous_linear_constraint_set_eq_transpose_range_dual <;> assumption

#print axioms recovered_15

theorem recovered_16
    (B : Matrix ι κ ℝ) (b : ι → ℝ) (x₀ : κ → ℝ)
    (hx₀ : x₀ ∈ affine_linear_constraint_set B b) :
    support_function (affine_linear_constraint_set B b) =
      fun y ↦ (y x₀ : EReal) + (δ_ (transpose_range_dual B)) y := by
  first
  | exact _root_.support_affine_linear_constraint_set_eq_eval_add_indicator_dual
  | exact _root_.support_affine_linear_constraint_set_eq_eval_add_indicator_dual (B := B) (b := b) (x₀ := x₀) (hx₀ := hx₀)
  | solve | apply _root_.support_affine_linear_constraint_set_eq_eval_add_indicator_dual <;> assumption

#print axioms recovered_16
end


end


end Recovery_F_c5552a8628954324526b4d3c
