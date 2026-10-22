import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_8
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_10
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_7
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_9
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_1
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_5
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cc4655235b7243a12a5b6849

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name












                                                                               

noncomputable section

universe v

open scoped Gradient Pointwise BigOperators

section

                                                                                       
                                            

private lemma recovered_0
    {φ : ℕ → ℝ}
    (hanti : Antitone φ)
    (hbelow : BddBelow (Set.range φ)) :
    Filter.Tendsto (fun k ↦ φ k - φ (k + 1)) Filter.atTop (nhds 0) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.objective_gap_tendsto_zero_of_antitone_bddBelow")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.objective_gap_tendsto_zero_of_antitone_bddBelow") (φ := φ) (hanti := hanti) (hbelow := hbelow)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.objective_gap_tendsto_zero_of_antitone_bddBelow") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.objective_gap_tendsto_zero_of_antitone_bddBelow") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    (φ : ℕ → ℝ) (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ φ n - φ (n + 1)) =
      φ 0 - φ (k + 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.proximal_gradient_real_objective_telescope")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.proximal_gradient_real_objective_telescope") (φ := φ) (k := k)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.proximal_gradient_real_objective_telescope") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.proximal_gradient_real_objective_telescope") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {c : ℝ}
    (hc : 0 < c)
    (hscaled :
      Filter.Tendsto (fun k ↦ c * ‖u k‖ ^ (2 : ℕ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero") (E := E) (u := u) (c := c) (hc := hc) (hscaled := hscaled)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.tendsto_zero_of_scaled_sq_norm_tendsto_zero") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    {E : Type*} [TopologicalSpace E]
    {h : E → EReal} (hclosed : LowerSemicontinuous h) {z : ℕ → E} {xBar : E}
    (hz : Filter.Tendsto z Filter.atTop (nhds xBar)) :
    h xBar ≤ Filter.liminf (fun n ↦ h (z n)) Filter.atTop := by
  first
  | exact _root_.lowerSemicontinuous_value_le_liminf_along_sequence
  | exact _root_.lowerSemicontinuous_value_le_liminf_along_sequence (E := E) (h := h) (hclosed := hclosed) (z := z) (xBar := xBar) (hz := hz)
  | solve | apply _root_.lowerSemicontinuous_value_le_liminf_along_sequence <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_value_le_liminf_along_sequence <;> assumption

#print axioms recovered_3

private lemma recovered_4
    {u : ℕ → EReal} {c : EReal} (huc : ∀ᶠ k in Filter.atTop, u k ≤ c) :
    Filter.liminf u Filter.atTop ≤ c := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.liminf_le_constant_of_eventually_le_ereal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.liminf_le_constant_of_eventually_le_ereal") (u := u) (c := c) (huc := huc)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.liminf_le_constant_of_eventually_le_ereal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.liminf_le_constant_of_eventually_le_ereal") <;> assumption

#print axioms recovered_4
section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

section

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}
variable [Nonempty (Fin p)]

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

                                                                                                
                                                                                      
             
                                                                                              
                                                                                               
                                                                     
                                                                                    
                                                                                               
                             
                                                                                               
           
                                                                                               
                                                                                            
                                                                                   
                           

             
                                                                                        
                     
                                                                                         
             
                                                                                                 
                   

local notation "x0I" => hproblem.interior_effective_domain_point x0
local notation "x[" k "]" =>
  cyclic_block_proximal_gradient_method hproblem x0I k
local notation "hcore" => hproblem.toIsBlockProximalGradientProblem
local notation "Lmin" => cbpg_min_block_stepsize Li
local notation "F" => composite_model_objective f (separableSum g)
local notation "Ccbpg" => cbpg_sufficient_decrease_constant Lf Li
local notation "toPiLp" =>
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)
set_option quotPrecheck false in
local notation "Gcbpg" =>
  fun k ↦ toPiLp (fun i ↦ G[Lmin; hcore] x[k] i)
local notation "Rcbpg" =>
  fun k ↦ best_achieved_function_value (fun y ↦ ‖y‖) Gcbpg k

omit [Nonempty (Fin p)] in
                                                                                             
                               

private lemma recovered_5
    (k : ℕ) :
    x[k] ∈ effective_domain (separableSum g) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.cbpg_outer_iterate_mem_effective_domain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.cbpg_outer_iterate_mem_effective_domain") (k := k)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.cbpg_outer_iterate_mem_effective_domain") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_12.0.cbpg_outer_iterate_mem_effective_domain") <;> assumption

#print axioms recovered_5

lemma recovered_6
    (k : ℕ) :
    (Ccbpg / (p : ℝ)) * ‖Gcbpg k‖ ^ (2 : ℕ) ≤
      (F x[k]).toReal - (F x[k + 1]).toReal := by
  first
  | exact _root_.cbpg_real_sufficient_decrease_gradient_mapping
  | exact _root_.cbpg_real_sufficient_decrease_gradient_mapping (k := k)
  | solve | apply _root_.cbpg_real_sufficient_decrease_gradient_mapping <;> assumption
  | solve | symm; apply _root_.cbpg_real_sufficient_decrease_gradient_mapping <;> assumption

#print axioms recovered_6

lemma recovered_7
    (k : ℕ) :
    (k + 1 : ℝ) * Rcbpg k ^ (2 : ℕ) ≤
      Finset.sum (Finset.range (k + 1))
        (fun n ↦ ‖Gcbpg n‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.cbpg_best_gradient_mapping_sq_mul_prefix_length_le_sum
  | exact _root_.cbpg_best_gradient_mapping_sq_mul_prefix_length_le_sum (k := k)
  | solve | apply _root_.cbpg_best_gradient_mapping_sq_mul_prefix_length_le_sum <;> assumption
  | solve | symm; apply _root_.cbpg_best_gradient_mapping_sq_mul_prefix_length_le_sum <;> assumption

#print axioms recovered_7

theorem recovered_8 :
    Filter.Tendsto Gcbpg Filter.atTop (nhds 0) := by
  first
  | exact _root_.cbpg_gradient_mapping_tendsto_zero
  | solve | apply _root_.cbpg_gradient_mapping_tendsto_zero <;> assumption
  | solve | symm; apply _root_.cbpg_gradient_mapping_tendsto_zero <;> assumption

#print axioms recovered_8

theorem recovered_9
    (k : ℕ) :
    Rcbpg k ≤
      Real.sqrt ((p : ℝ) * ((F x0).toReal - FOpt)) /
        Real.sqrt (Ccbpg * (k + 1 : ℝ)) := by
  first
  | exact _root_.cbpg_best_gradient_mapping_norm_le_rate
  | exact _root_.cbpg_best_gradient_mapping_norm_le_rate (k := k)
  | solve | apply _root_.cbpg_best_gradient_mapping_norm_le_rate <;> assumption
  | solve | symm; apply _root_.cbpg_best_gradient_mapping_norm_le_rate <;> assumption

#print axioms recovered_9
end

section

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}
variable [Nonempty (Fin p)]
variable [InnerProductSpace ℝ ((i : Fin p) → Ei i)]
variable [FiniteDimensional ℝ ((i : Fin p) → Ei i)]


instance : ProperSpace ((i : Fin p) → Ei i) := by
  infer_instance

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

local notation "x0I" => hproblem.interior_effective_domain_point x0
local notation "xSeq" => cyclic_block_proximal_gradient_method hproblem x0I
local notation "x[" k "]" =>
  cyclic_block_proximal_gradient_method hproblem x0I k
local notation "hcore" => hproblem.toIsBlockProximalGradientProblem
local notation "Lmin" => cbpg_min_block_stepsize Li
local notation "toPiLp" =>
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)
local notation "F" => composite_model_objective f (separableSum g)
set_option quotPrecheck false in
local notation "Gcbpg" =>
  fun k ↦ toPiLp (fun i ↦ G[Lmin; hcore] x[k] i)

local instance recovered_11 : DecidableEq (Fin p) := Classical.decEq _

                                                                           
                                                                                             
                                                                                              
                                                                                                 
                                                                                                 
                

example : @recovered_11 = (by first | exact @_root_.theorem11_12_decidableEqFin | (apply _root_.theorem11_12_decidableEqFin <;> assumption) | (intros; apply _root_.theorem11_12_decidableEqFin <;> assumption)) := rfl
#print axioms recovered_11
omit [Nonempty (Fin p)] [InnerProductSpace ℝ ((i : Fin p) → Ei i)]
  [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
                                                                                                 
                                                                                                
                                                                                             

lemma recovered_12
    {xBar : (i : Fin p) → Ei i}
    (hxBar : MapClusterPt xBar Filter.atTop xSeq) :
    xBar ∈ effective_domain (separableSum g) := by
  first
  | exact _root_.cbpg_cluster_point_mem_effective_domain
  | exact _root_.cbpg_cluster_point_mem_effective_domain (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.cbpg_cluster_point_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.cbpg_cluster_point_mem_effective_domain <;> assumption

#print axioms recovered_12
omit [Nonempty (Fin p)] [InnerProductSpace ℝ ((i : Fin p) → Ei i)]
  [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
                                                                                                
                            
                                                                                          
                           

lemma recovered_13
    (M : PosReal) (i : Fin p)
    {x y : (j : Fin p) → Ei j}
    (hx : x ∈ interior (effective_domain f))
    (hy : y ∈ interior (effective_domain f)) :
    ‖G[M; hcore] x i - G[M; hcore] y i‖ ≤
      (((2 : ℝ) * (M : ℝ)) + (Lf : ℝ)) * ‖toPiLp x - toPiLp y‖ := by
  first
  | exact _root_.cbpg_partial_gradient_mapping_difference_le_textbook_rhs
  | exact _root_.cbpg_partial_gradient_mapping_difference_le_textbook_rhs (M := M) (i := i) (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply _root_.cbpg_partial_gradient_mapping_difference_le_textbook_rhs <;> assumption
  | solve | symm; apply _root_.cbpg_partial_gradient_mapping_difference_le_textbook_rhs <;> assumption

#print axioms recovered_13
omit [InnerProductSpace ℝ ((i : Fin p) → Ei i)]
  [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
                                                                                             
                                                                                          
                       

lemma recovered_14
    {ψ : ℕ → ℕ}
    (hψmono : StrictMono ψ) :
    ∀ i : Fin p,
      Filter.Tendsto
        (fun n ↦ G[Lmin; hcore] x[ψ n] i)
        Filter.atTop
        (nhds 0) := by
  first
  | exact _root_.coordinate_residual_tendsto_zero_of_pilp_residual_tendsto_zero
  | exact _root_.coordinate_residual_tendsto_zero_of_pilp_residual_tendsto_zero (ψ := ψ) (hψmono := hψmono)
  | solve | apply _root_.coordinate_residual_tendsto_zero_of_pilp_residual_tendsto_zero <;> assumption
  | solve | symm; apply _root_.coordinate_residual_tendsto_zero_of_pilp_residual_tendsto_zero <;> assumption

#print axioms recovered_14
omit [∀ i, ProperSpace (Ei i)] [Nonempty (Fin p)]
  [InnerProductSpace ℝ ((i : Fin p) → Ei i)]
  [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in
                                                                                            
                                                                                         
                                               

lemma recovered_15
    {x : (i : Fin p) → Ei i}
    (hx : x ∈ interior (effective_domain f)) :
    (WithLp.toLp 2 x : PiLp 2 Ei) ∈
      interior (effective_domain (fun z : PiLp 2 Ei ↦ f z)) := by
  first
  | exact _root_.toPiLp_mem_interior_effective_domain
  | exact _root_.toPiLp_mem_interior_effective_domain (x := x) (hx := hx)
  | solve | apply _root_.toPiLp_mem_interior_effective_domain <;> assumption
  | solve | symm; apply _root_.toPiLp_mem_interior_effective_domain <;> assumption

#print axioms recovered_15
omit [InnerProductSpace ℝ ((i : Fin p) → Ei i)] in
                                                                                                 
                                                                           

lemma recovered_16
    {x : (i : Fin p) → Ei i}
    (hx : x ∈ effective_domain (separableSum g))
    (hzero : ∀ i : Fin p, G[Lmin; hcore] x i = 0) :
    hproblem.aggregate_gradient_mapping Lmin (WithLp.toLp 2 x) = 0 := by
  first
  | exact _root_.aggregate_gradient_mapping_eq_zero_of_block_zero
  | exact _root_.aggregate_gradient_mapping_eq_zero_of_block_zero (x := x) (hx := hx) (hzero := hzero)
  | solve | apply _root_.aggregate_gradient_mapping_eq_zero_of_block_zero <;> assumption
  | solve | symm; apply _root_.aggregate_gradient_mapping_eq_zero_of_block_zero <;> assumption

#print axioms recovered_16

lemma recovered_17
    {x : (i : Fin p) → Ei i}
    (hx : x ∈ effective_domain (separableSum g))
    (hzero : ∀ i : Fin p, G[Lmin; hcore] x i = 0) :
    @is_stationary_point
      ((i : Fin p) → Ei i)
      _ _ (rawTupleFiniteDimensional (ι := Fin p) (Ei := Ei))
      f
      (separableSum g)
      x := by
  first
  | exact _root_.cbpg_block_residual_zero_implies_stationary
  | exact _root_.cbpg_block_residual_zero_implies_stationary (x := x) (hx := hx) (hzero := hzero)
  | solve | apply _root_.cbpg_block_residual_zero_implies_stationary <;> assumption
  | solve | symm; apply _root_.cbpg_block_residual_zero_implies_stationary <;> assumption

#print axioms recovered_17
omit [InnerProductSpace ℝ ((i : Fin p) → Ei i)]
  [FiniteDimensional ℝ ((i : Fin p) → Ei i)] in

lemma recovered_18
    {xBar : (i : Fin p) → Ei i}
    (hxBar : MapClusterPt xBar Filter.atTop xSeq) :
    ∀ i : Fin p, G[Lmin; hcore] xBar i = 0
    := by
  first
  | exact _root_.cbpg_cluster_limit_block_residual_eq_zero
  | exact _root_.cbpg_cluster_limit_block_residual_eq_zero (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.cbpg_cluster_limit_block_residual_eq_zero <;> assumption
  | solve | symm; apply _root_.cbpg_cluster_limit_block_residual_eq_zero <;> assumption

#print axioms recovered_18

theorem recovered_19
    {xBar : (i : Fin p) → Ei i}
    (hxBar : MapClusterPt xBar Filter.atTop xSeq) :
    @is_stationary_point
      ((i : Fin p) → Ei i)
      _ _ (rawTupleFiniteDimensional (ι := Fin p) (Ei := Ei))
      f
      (separableSum g)
      xBar := by
  first
  | exact _root_.cbpg_cluster_point_is_stationary
  | exact _root_.cbpg_cluster_point_is_stationary (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.cbpg_cluster_point_is_stationary <;> assumption
  | solve | symm; apply _root_.cbpg_cluster_point_is_stationary <;> assumption

#print axioms recovered_19
end

end

end


end


end Recovery_F_cc4655235b7243a12a5b6849
