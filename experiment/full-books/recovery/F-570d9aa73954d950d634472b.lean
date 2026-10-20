import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_15
import ReasLib.Analysis.Optimization.DualProjectedSubgradientLP
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_570d9aa73954d950d634472b



                                                                               

open Matrix
open WithLp (toLp)

noncomputable section

section

variable {m n : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)
local notation "X" => Fin n → ℝ

                                                                             
                                                                                                 
                                                                                           
                                                                                           
                                                                                                   
                                                                                           
                   

                                                                            

def recovered_0
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X) (lam : Fin m → NNReal) : X :=
  c + Aᵀ *ᵥ fun i ↦ (lam i : ℝ)

                                                                                              
                                       
                                                                                             
                            

example : @recovered_0 = (by first | exact @_root_.DualProjectedSubgradientLP.scoreVector | (apply _root_.DualProjectedSubgradientLP.scoreVector <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.scoreVector <;> assumption)) := rfl
#print axioms recovered_0
abbrev dual_projected_subgradient_lp_score_vector
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X) (lam : Fin m → NNReal) : X :=
  c + Aᵀ *ᵥ fun i ↦ (lam i : ℝ)

                                                                                              
                                       
                                                                                             
                            

@[simp] theorem recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X) (lam : Fin m → NNReal) (i : Fin n) :
    dual_projected_subgradient_lp_score_vector A c lam i =
      c i + (Aᵀ *ᵥ fun j ↦ (lam j : ℝ)) i := by
  -- Unfold the score vector once; its coordinates are exactly those of `c + Aᵀ λ`.
  rfl

/-  The minimizing index selected at the multiplier `λ`. -/

#print axioms recovered_1
alias «dual_projected_subgradient_lp_score_vector_apply» := recovered_1

def recovered_2
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : Fin n :=
  iSel lam

                                                                                            

example : @recovered_2 = (by first | exact @_root_.DualProjectedSubgradientLP.selectedIndex | (apply _root_.DualProjectedSubgradientLP.selectedIndex <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.selectedIndex <;> assumption)) := rfl
#print axioms recovered_2
abbrev dual_projected_subgradient_lp_selected_index
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : Fin n :=
  iSel lam

                                                                                            

def recovered_3
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : X :=
  Pi.single (dual_projected_subgradient_lp_selected_index iSel lam) 1

                                                                                                 
                                                                  
                                                                                                  

example : @recovered_3 = (by first | exact @_root_.DualProjectedSubgradientLP.primalVertex | (apply _root_.DualProjectedSubgradientLP.primalVertex <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.primalVertex <;> assumption)) := rfl
#print axioms recovered_3
abbrev dual_projected_subgradient_lp_primal_vertex
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : X :=
  Pi.single (dual_projected_subgradient_lp_selected_index iSel lam) 1

                                                                                                 
                                                                  
                                                                                                  

@[simp] theorem recovered_4
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) :
    dual_projected_subgradient_lp_primal_vertex iSel lam =
      Pi.single (dual_projected_subgradient_lp_selected_index iSel lam) 1 := by
  -- Unfold the selected primal vertex; it is definitionally the chosen basis vector.
  rfl

/-  The residual vector `A x - b`, viewed in Euclidean multiplier space `ℝ^m`. -/

#print axioms recovered_4
alias «dual_projected_subgradient_lp_primal_vertex_eq» := recovered_4

def recovered_5
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : X) : Λ :=
  toLp 2 (A *ᵥ x - b)

                                                                                                 
                                
                                                                                   
                 

example : @recovered_5 = (by first | exact @_root_.DualProjectedSubgradientLP.residualVector | (apply _root_.DualProjectedSubgradientLP.residualVector <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.residualVector <;> assumption)) := rfl
#print axioms recovered_5
abbrev dual_projected_subgradient_lp_residual_vector
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : X) : Λ :=
  toLp 2 (A *ᵥ x - b)

                                                                                                 
                                
                                                                                   
                 

@[simp] theorem recovered_6
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : X) (i : Fin m) :
    dual_projected_subgradient_lp_residual_vector A b x i = (A *ᵥ x) i - b i := by
  -- Unfold the residual vector once; `WithLp.toLp` preserves the displayed coordinates.
  rfl

/-  The coordinatewise projected multiplier update of Algorithm 8.15. -/

#print axioms recovered_6
alias «dual_projected_subgradient_lp_residual_vector_apply» := recovered_6

def recovered_7
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (k : ℕ) (lam : Fin m → NNReal) :
    Fin m → NNReal :=
  let x := dual_projected_subgradient_lp_primal_vertex iSel lam
  fun i ↦
    Real.toNNReal
      ((lam i : ℝ) +
        (1 / Real.sqrt (((k + 1 : ℕ) : ℝ))) *
          (dual_projected_subgradient_lp_residual_vector A b x i /
            ‖dual_projected_subgradient_lp_residual_vector A b x‖))

                                                                                          
                                                                                      
                                                                                
                            
                                                                   

example : @recovered_7 = (by first | exact @_root_.DualProjectedSubgradientLP.multiplierUpdate | (apply _root_.DualProjectedSubgradientLP.multiplierUpdate <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.multiplierUpdate <;> assumption)) := rfl
#print axioms recovered_7
abbrev dual_projected_subgradient_lp_multiplier_update
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (k : ℕ) (lam : Fin m → NNReal) :
    Fin m → NNReal :=
  let x := dual_projected_subgradient_lp_primal_vertex iSel lam
  fun i ↦
    Real.toNNReal
      ((lam i : ℝ) +
        (1 / Real.sqrt (((k + 1 : ℕ) : ℝ))) *
          (dual_projected_subgradient_lp_residual_vector A b x i /
            ‖dual_projected_subgradient_lp_residual_vector A b x‖))

                                                                                          
                                                                                      
                                                                                
                            
                                                                   

def recovered_8
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) : ℕ → Fin m → NNReal
  | 0 => lam0
  | k + 1 =>
      let lamk := recovered_8 A b iSel lam0 k
      dual_projected_subgradient_lp_multiplier_update A b iSel k lamk

                                                                             

theorem recovered_owner_equation_8 (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) : recovered_8 (A := A) (b := b) (iSel := iSel) (lam0 := lam0) = (_root_.DualProjectedSubgradientLP.iterate A b iSel lam0) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [recovered_8, DualProjectedSubgradientLP.iterate, ih]
      rfl
#print axioms recovered_owner_equation_8
#print axioms recovered_8
noncomputable abbrev dual_projected_subgradient_lp_method := @_root_.DualProjectedSubgradientLP.iterate

def recovered_9
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : Fin n :=
  dual_projected_subgradient_lp_selected_index iSel
    (dual_projected_subgradient_lp_method A b iSel lam0 k)

                                                                                            

example : @recovered_9 = (by first | exact @_root_.DualProjectedSubgradientLP.selectedIndexIterate | (apply _root_.DualProjectedSubgradientLP.selectedIndexIterate <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.selectedIndexIterate <;> assumption)) := rfl
#print axioms recovered_9
abbrev dual_projected_subgradient_lp_selected_index_iterate
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : Fin n :=
  dual_projected_subgradient_lp_selected_index iSel
    (dual_projected_subgradient_lp_method A b iSel lam0 k)

                                                                                            

def recovered_10
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : X :=
  dual_projected_subgradient_lp_primal_vertex iSel
    (dual_projected_subgradient_lp_method A b iSel lam0 k)

                                                                                           
                                                 

example : @recovered_10 = (by first | exact @_root_.DualProjectedSubgradientLP.primalIterate | (apply _root_.DualProjectedSubgradientLP.primalIterate <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.primalIterate <;> assumption)) := rfl
#print axioms recovered_10
abbrev dual_projected_subgradient_lp_primal_iterate
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : X :=
  dual_projected_subgradient_lp_primal_vertex iSel
    (dual_projected_subgradient_lp_method A b iSel lam0 k)

                                                                                           
                                                 

def recovered_11
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X)
    (iSel : (Fin m → NNReal) → Fin n) : Prop :=
  ∀ lam : Fin m → NNReal, ∀ j : Fin n,
    dual_projected_subgradient_lp_score_vector A c lam
        (dual_projected_subgradient_lp_selected_index iSel lam) ≤
      dual_projected_subgradient_lp_score_vector A c lam j


example : @recovered_11 = (by first | exact @_root_.DualProjectedSubgradientLP.IsAdmissible | (apply _root_.DualProjectedSubgradientLP.IsAdmissible <;> assumption) | (intros; apply _root_.DualProjectedSubgradientLP.IsAdmissible <;> assumption)) := rfl
#print axioms recovered_11
abbrev dual_projected_subgradient_lp_index_rule_is_admissible
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X)
    (iSel : (Fin m → NNReal) → Fin n) : Prop :=
  ∀ lam : Fin m → NNReal, ∀ j : Fin n,
    dual_projected_subgradient_lp_score_vector A c lam
        (dual_projected_subgradient_lp_selected_index iSel lam) ≤
      dual_projected_subgradient_lp_score_vector A c lam j

section

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : X)
variable (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal)

local notation "lam[" k "]" =>
  dual_projected_subgradient_lp_method A b iSel lam0 k

local notation "i[" k "]" =>
  dual_projected_subgradient_lp_selected_index_iterate A b iSel lam0 k

local notation "x[" k "]" =>
  dual_projected_subgradient_lp_primal_iterate A b iSel lam0 k

                                                                                             
       
                                                                                       
              

@[simp] theorem recovered_12 :
    lam[0] = lam0 := by
  -- The recursive definition starts the multiplier sequence at the prescribed initial point.
  rfl

-- Proof sketch: unfold `dual_projected_subgradient_lp_selected_index_iterate`; by definition,
-- `i_k` is obtained by applying the selection rule to the current multiplier iterate `λ^k`.
/-  The selected index at step `k` is obtained by applying the minimizing-index rule to
`λ^k`. -/

#print axioms recovered_12
alias «dual_projected_subgradient_lp_method_zero» := recovered_12

@[simp] theorem recovered_13 (k : ℕ) :
    i[k] = dual_projected_subgradient_lp_selected_index iSel lam[k] := by
  -- By definition, the selected index at step `k` is computed from the current iterate `λ^k`.
  rfl

-- Proof sketch: unfold `dual_projected_subgradient_lp_primal_iterate`; the primal iterate is
-- definitionally the selected simplex vertex at the current multiplier iterate.
/-  The primal iterate `x^k` is the selected simplex vertex associated to `λ^k`. -/

#print axioms recovered_13
alias «dual_projected_subgradient_lp_selected_index_iterate_eq» := recovered_13

@[simp] theorem recovered_14 (k : ℕ) :
    x[k] = dual_projected_subgradient_lp_primal_vertex iSel lam[k] := by
  -- By definition, the primal iterate is the selected simplex vertex at the current multiplier.
  rfl

-- Proof sketch: unfold the recursive clause of `dual_projected_subgradient_lp_method` at
-- `k + 1`.
/-  One step of Algorithm 8.15 updates the current multiplier by the projected normalized
residual step computed from the current selected simplex vertex. -/

#print axioms recovered_14
alias «dual_projected_subgradient_lp_primal_iterate_eq» := recovered_14

theorem recovered_15 (k : ℕ) :
    lam[k + 1] =
      dual_projected_subgradient_lp_multiplier_update A b iSel k lam[k] := by
  exact _root_.DualProjectedSubgradientLP.iterate_succ A b iSel lam0 k
#print axioms recovered_15
alias «dual_projected_subgradient_lp_method_succ» := recovered_15

theorem recovered_16
    (c : X) (h : dual_projected_subgradient_lp_index_rule_is_admissible A c iSel) (k : ℕ)
    (j : Fin n) :
    dual_projected_subgradient_lp_score_vector A c lam[k] i[k] ≤
      dual_projected_subgradient_lp_score_vector A c lam[k] j := by
  -- Specialize admissibility at the current multiplier iterate `λ^k`.
  simpa using h lam[k] j


#print axioms recovered_16
alias «dual_projected_subgradient_lp_selected_index_iterate_minimizes» := recovered_16
end

end


end


end Recovery_F_570d9aa73954d950d634472b
