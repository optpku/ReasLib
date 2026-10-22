import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_8.Duplication
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NormedSpace
import ReasLib.Analysis.Normed.Lp.PiLp
import ReasLib.Analysis.Optimization.DualProximalGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5d6e32d123085000456cfda8





open scoped ENNReal BigOperators

noncomputable section

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                  
                                                                                  

abbrev recovered_0
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) : E →L[ℝ] PiLp (2 : ENNReal) (fun _ : Fin p ↦ E) :=
  ((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun _ : Fin p ↦ ContinuousLinearMap.id ℝ E)

                                                                              

example : @recovered_0 = (by first | exact @_root_.dual_block_duplication | (apply _root_.dual_block_duplication <;> assumption) | (intros; apply _root_.dual_block_duplication <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (p : ℕ) (z : E) (i : Fin p) :
    dual_block_duplication E p z i = z := by
  first
  | exact _root_.dual_block_duplication_apply
  | exact _root_.dual_block_duplication_apply (p := p) (z := z) (i := i)
  | solve | apply _root_.dual_block_duplication_apply <;> assumption
  | solve | symm; apply _root_.dual_block_duplication_apply <;> assumption

#print axioms recovered_1

lemma recovered_2
    (p : ℕ) (z : E) :
    ‖dual_block_duplication E p z‖ ^ (2 : ℕ) = (p : ℝ) * ‖z‖ ^ (2 : ℕ) := by
  first
  | exact _root_.dual_block_duplication_norm_sq_apply
  | exact _root_.dual_block_duplication_norm_sq_apply (p := p) (z := z)
  | solve | apply _root_.dual_block_duplication_norm_sq_apply <;> assumption
  | solve | symm; apply _root_.dual_block_duplication_norm_sq_apply <;> assumption

#print axioms recovered_2

lemma recovered_3
    (p : ℕ) (z : E) :
    ‖dual_block_duplication E p z‖ = Real.sqrt (p : ℝ) * ‖z‖ := by
  first
  | exact _root_.dual_block_duplication_norm_apply
  | exact _root_.dual_block_duplication_norm_apply (p := p) (z := z)
  | solve | apply _root_.dual_block_duplication_norm_apply <;> assumption
  | solve | symm; apply _root_.dual_block_duplication_norm_apply <;> assumption

#print axioms recovered_3
end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

                                                                                                  
       

theorem recovered_4
    (p : ℕ) :
    ‖dual_block_duplication E p‖ ^ (2 : ℕ) = (p : ℝ) := by
  first
  | exact _root_.dual_block_duplication_opNorm_sq
  | exact _root_.dual_block_duplication_opNorm_sq (p := p)
  | solve | apply _root_.dual_block_duplication_opNorm_sq <;> assumption
  | solve | symm; apply _root_.dual_block_duplication_opNorm_sq <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (σ : PosReal) (p : ℕ) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (dual_block_duplication E p) σ =
      (p : ℝ) / (σ : ℝ) := by
  first
  | exact _root_.dual_block_duplication_fdpg_lipschitz_constant_eq
  | exact _root_.dual_block_duplication_fdpg_lipschitz_constant_eq (σ := σ) (p := p)
  | solve | apply _root_.dual_block_duplication_fdpg_lipschitz_constant_eq <;> assumption
  | solve | symm; apply _root_.dual_block_duplication_fdpg_lipschitz_constant_eq <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_5d6e32d123085000456cfda8
