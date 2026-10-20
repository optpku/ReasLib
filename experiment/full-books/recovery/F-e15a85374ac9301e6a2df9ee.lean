import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_34
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_3
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Recall
import ReasLib.Analysis.Convex.StdSimplex
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e15a85374ac9301e6a2df9ee

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

section

variable {n : ℕ}
variable {xStar g : Fin n → ℝ}

local notation "Δ" => stdSimplex ℝ (Fin n)

                                                                                                  
                                                                                                 
       

def recovered_0
    (xStar g : Fin n → ℝ) (μ : ℝ) : Prop :=
  (∀ i : Fin n, 0 < xStar i → g i = μ) ∧
    ∀ i : Fin n, xStar i = 0 → μ ≤ g i


example : @recovered_0 = (by first | exact @_root_.IsStdSimplexMultiplier | (apply _root_.IsStdSimplexMultiplier <;> assumption) | (intros; apply _root_.IsStdSimplexMultiplier <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsStdSimplexMultiplier
    (xStar g : Fin n → ℝ) (μ : ℝ) : Prop :=
  (∀ i : Fin n, 0 < xStar i → g i = μ) ∧
    ∀ i : Fin n, xStar i = 0 → μ ≤ g i

namespace IsStdSimplexMultiplier


lemma recovered_1 {μ : ℝ} (h : IsStdSimplexMultiplier xStar g μ) (i : Fin n)
    (hi : 0 < xStar i) :
    g i = μ := by
  first
  | exact _root_.IsStdSimplexMultiplier.eq_of_pos
  | exact _root_.IsStdSimplexMultiplier.eq_of_pos (μ := μ) (h := h) (i := i) (hi := hi)
  | solve | apply _root_.IsStdSimplexMultiplier.eq_of_pos <;> assumption
  | solve | symm; apply _root_.IsStdSimplexMultiplier.eq_of_pos <;> assumption

#print axioms IsStdSimplexMultiplier.recovered_1
alias «eq_of_pos» := IsStdSimplexMultiplier.recovered_1

lemma recovered_2 {μ : ℝ} (h : IsStdSimplexMultiplier xStar g μ) (i : Fin n)
    (hi : xStar i = 0) :
    μ ≤ g i := by
  first
  | exact _root_.IsStdSimplexMultiplier.le_of_eq_zero
  | exact _root_.IsStdSimplexMultiplier.le_of_eq_zero (μ := μ) (h := h) (i := i) (hi := hi)
  | solve | apply _root_.IsStdSimplexMultiplier.le_of_eq_zero <;> assumption
  | solve | symm; apply _root_.IsStdSimplexMultiplier.le_of_eq_zero <;> assumption

#print axioms IsStdSimplexMultiplier.recovered_2
alias «le_of_eq_zero» := IsStdSimplexMultiplier.recovered_2
end IsStdSimplexMultiplier

                                                                                                 
                                                            

private lemma recovered_3
    (hxStar : xStar ∈ Δ) :
    -dotProductEquiv ℝ (Fin n) g ∈ N[Δ](xStar) ↔
      ∀ x ∈ Δ, 0 ≤ dotProduct g (x - xStar) := by
                                                                                         
  rw [mem_normal_cone Δ hxStar (-dotProductEquiv ℝ (Fin n) g)]
  constructor
  · intro h x hx
                                                                                          
    simpa using h x hx
  · intro h x hx
                                                                                                
    simpa using h x hx
#print axioms recovered_3
alias «neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_forall_dotProduct_sub_nonneg» := recovered_3

lemma recovered_4 (hxStar : xStar ∈ Δ) :
    ∃ i : Fin n, 0 < xStar i := by
  first
  | exact _root_.exists_pos_of_mem_stdSimplex
  | exact _root_.exists_pos_of_mem_stdSimplex (hxStar := hxStar)
  | solve | apply _root_.exists_pos_of_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.exists_pos_of_mem_stdSimplex <;> assumption

#print axioms recovered_4
alias «exists_pos_of_mem_stdSimplex» := recovered_4

lemma recovered_5 (hxStar : xStar ∈ Δ) (i j : Fin n) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ xStar i) :
    xStar + ε • (Pi.single j 1 - Pi.single i 1) ∈ Δ := by
  first
  | exact _root_.shiftMass_mem_stdSimplex
  | exact _root_.shiftMass_mem_stdSimplex (hxStar := hxStar) (i := i) (j := j) (ε := ε) (hε_nonneg := hε_nonneg) (hε_le := hε_le)
  | solve | apply _root_.shiftMass_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.shiftMass_mem_stdSimplex <;> assumption

#print axioms recovered_5
alias «shiftMass_mem_stdSimplex» := recovered_5

lemma recovered_6 (i j : Fin n) (ε : ℝ) :
    dotProduct g ((xStar + ε • (Pi.single j 1 - Pi.single i 1)) - xStar) =
      ε * (g j - g i) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StdSimplex.0.dotProduct_shiftMass_sub")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StdSimplex.0.dotProduct_shiftMass_sub") (i := i) (j := j) (ε := ε)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StdSimplex.0.dotProduct_shiftMass_sub") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StdSimplex.0.dotProduct_shiftMass_sub") <;> assumption

#print axioms recovered_6
alias «dotProduct_shiftMass_sub» := recovered_6

theorem recovered_7
    (hxStar : xStar ∈ Δ) :
    -dotProductEquiv ℝ (Fin n) g ∈ N[Δ](xStar) ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ := by
  first
  | exact _root_.neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier
  | exact _root_.neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier (hxStar := hxStar)
  | solve | apply _root_.neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier <;> assumption
  | solve | symm; apply _root_.neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier <;> assumption

#print axioms recovered_7
alias «neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier» := recovered_7

theorem recovered_8
    (hxStar : xStar ∈ Δ) :
    (∀ x ∈ Δ, 0 ≤ dotProduct g (x - xStar)) ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ := by
  first
  | exact _root_.dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier
  | exact _root_.dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier (hxStar := hxStar)
  | solve | apply _root_.dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier <;> assumption
  | solve | symm; apply _root_.dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier <;> assumption

#print axioms recovered_8
alias «dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier» := recovered_8
end



end Recovery_F_e15a85374ac9301e6a2df9ee
