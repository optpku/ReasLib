import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_52cb265a1845b2eb3191a95e

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-  Helper for Proposition 2.3: on the polar cone, the pairing image of `K` has greatest element
`0`. -/

private lemma recovered_0
    (K : Set E) (h0 : (0 : E) ∈ K) {y : Module.Dual ℝ E} (hy : y ∈ polar_cone K) :
    IsGreatest ((fun x : E ↦ (y x : EReal)) '' K) 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.isGreatest_supportFunctionImage_zero_of_memPolarCone")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.isGreatest_supportFunctionImage_zero_of_memPolarCone") (K := K) (h0 := h0) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.isGreatest_supportFunctionImage_zero_of_memPolarCone") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    (K : Set E) {y : Module.Dual ℝ E} (hy : y ∉ polar_cone K) :
    ∃ x ∈ K, 0 < y x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.exists_pos_eval_of_not_memPolarCone")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.exists_pos_eval_of_not_memPolarCone") (K := K) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.exists_pos_eval_of_not_memPolarCone") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (K : Set E) (hK : IsCone K) {y : Module.Dual ℝ E} (hx : ∃ x ∈ K, 0 < y x) :
    (σ_ K) y = ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.supportFunction_eq_top_of_exists_pos_eval")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.supportFunction_eq_top_of_exists_pos_eval") (K := K) (hK := hK) (y := y) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3.0.supportFunction_eq_top_of_exists_pos_eval") <;> assumption

#print axioms recovered_2

theorem recovered_3
    (K : Set E) (hK : IsCone K) (h0 : (0 : E) ∈ K) :
    σ_ K = δ_(polar_cone K) := by
  first
  | exact _root_.support_function_eq_indicatorFunction_polarCone
  | exact _root_.support_function_eq_indicatorFunction_polarCone (K := K) (hK := hK) (h0 := h0)
  | solve | apply _root_.support_function_eq_indicatorFunction_polarCone <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (K : Set E) (hK : IsCone K) (h0 : (0 : E) ∈ K) {y : Module.Dual ℝ E}
    (hy : y ∈ polar_cone K) :
    (σ_ K) y = 0 := by
  first
  | exact _root_.support_function_of_mem_polar_cone
  | exact _root_.support_function_of_mem_polar_cone (K := K) (hK := hK) (h0 := h0) (y := y) (hy := hy)
  | solve | apply _root_.support_function_of_mem_polar_cone <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (K : Set E) (hK : IsCone K) (h0 : (0 : E) ∈ K) {y : Module.Dual ℝ E}
    (hy : y ∉ polar_cone K) :
    (σ_ K) y = ⊤ := by
  first
  | exact _root_.support_function_of_not_mem_polar_cone
  | exact _root_.support_function_of_not_mem_polar_cone (K := K) (hK := hK) (h0 := h0) (y := y) (hy := hy)
  | solve | apply _root_.support_function_of_not_mem_polar_cone <;> assumption

#print axioms recovered_5
namespace PointedCone

local notation "IsCone " K:arg => _root_.IsCone (K : Set E)
local notation "σ_ " K:arg => support_function (K : Set E)

/-  A pointed cone is a cone in the source-facing sense of Definition 2.11. -/

theorem recovered_6 (K : PointedCone ℝ E) : IsCone K := by
  first
  | exact _root_.PointedCone.isCone
  | exact _root_.PointedCone.isCone (K := K)
  | solve | apply _root_.PointedCone.isCone <;> assumption

#print axioms PointedCone.recovered_6

abbrev recovered_7 (K : PointedCone ℝ E) : Set (Module.Dual ℝ E) :=
  polar_cone (K : Set E)


example : @PointedCone.recovered_7 = @_root_.PointedCone.polarCone := rfl
#print axioms PointedCone.recovered_7

@[simp] theorem recovered_8 (K : PointedCone ℝ E) (y : Module.Dual ℝ E) :
    y ∈ K.polarCone ↔ y ∈ polar_cone (K : Set E) := by
  first
  | exact _root_.PointedCone.mem_polarCone
  | exact _root_.PointedCone.mem_polarCone (K := K) (y := y)
  | solve | apply _root_.PointedCone.mem_polarCone <;> assumption

#print axioms PointedCone.recovered_8

theorem recovered_9 (K : PointedCone ℝ E) :
    σ_ K = δ_ K.polarCone := by
  first
  | exact _root_.PointedCone.support_function_eq_indicatorFunction_polarCone
  | exact _root_.PointedCone.support_function_eq_indicatorFunction_polarCone (K := K)
  | solve | apply _root_.PointedCone.support_function_eq_indicatorFunction_polarCone <;> assumption

#print axioms PointedCone.recovered_9

@[simp] theorem recovered_10
    (K : PointedCone ℝ E) {y : Module.Dual ℝ E} (hy : y ∈ K.polarCone) :
    (σ_ K) y = 0 := by
  first
  | exact _root_.PointedCone.support_function_of_mem_polar_cone
  | exact _root_.PointedCone.support_function_of_mem_polar_cone (K := K) (y := y) (hy := hy)
  | solve | apply _root_.PointedCone.support_function_of_mem_polar_cone <;> assumption

#print axioms PointedCone.recovered_10

@[simp] theorem recovered_11
    (K : PointedCone ℝ E) {y : Module.Dual ℝ E} (hy : y ∉ K.polarCone) :
    (σ_ K) y = ⊤ := by
  first
  | exact _root_.PointedCone.support_function_of_not_mem_polar_cone
  | exact _root_.PointedCone.support_function_of_not_mem_polar_cone (K := K) (y := y) (hy := hy)
  | solve | apply _root_.PointedCone.support_function_of_not_mem_polar_cone <;> assumption

#print axioms PointedCone.recovered_11
end PointedCone

end



end Recovery_F_52cb265a1845b2eb3191a95e
