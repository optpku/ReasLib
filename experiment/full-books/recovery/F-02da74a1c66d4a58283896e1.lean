import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_02da74a1c66d4a58283896e1

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

open EuclideanSpace
open WithLp (toLp ofLp)

                                                                                             
                                                           

                                                            

                                                  
                                                                            
                                                                                                 
                                                                               
                                                                                                
           

                                                                                             
                                                                                                  
                                                                                                

                                                                                             
                                                                                               
                                                           
namespace Proposition12_12Internal

                                                                                                 

theorem recovered_0 (i : Fin (n / 2)) :
    2 * i.1 < n - 1 := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_lt
  | exact _root_.one_dimensional_total_variation_even_edge_lt (i := i)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_lt <;> assumption

#print axioms Proposition12_12Internal.recovered_0
abbrev one_dimensional_total_variation_even_edge_lt := @Proposition12_12Internal.recovered_0

def recovered_1 (i : Fin (n / 2)) : Fin (n - 1) :=
  ⟨2 * i.1, one_dimensional_total_variation_even_edge_lt i⟩

                                                      

example : @Proposition12_12Internal.recovered_1 = @_root_.one_dimensional_total_variation_even_edge := rfl
#print axioms Proposition12_12Internal.recovered_1
abbrev one_dimensional_total_variation_even_edge := @Proposition12_12Internal.recovered_1

@[simp] theorem recovered_2 (i : Fin (n / 2)) :
    (one_dimensional_total_variation_even_edge i).1 = 2 * i.1 := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_val
  | exact _root_.one_dimensional_total_variation_even_edge_val (i := i)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_val <;> assumption

#print axioms Proposition12_12Internal.recovered_2
abbrev one_dimensional_total_variation_even_edge_val := @Proposition12_12Internal.recovered_2

theorem recovered_3 (i : Fin ((n - 1) / 2)) :
    2 * i.1 + 1 < n - 1 := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_lt
  | exact _root_.one_dimensional_total_variation_odd_edge_lt (i := i)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_lt <;> assumption

#print axioms Proposition12_12Internal.recovered_3
abbrev one_dimensional_total_variation_odd_edge_lt := @Proposition12_12Internal.recovered_3

def recovered_4 (i : Fin ((n - 1) / 2)) : Fin (n - 1) :=
  ⟨2 * i.1 + 1, one_dimensional_total_variation_odd_edge_lt i⟩

                                                         

example : @Proposition12_12Internal.recovered_4 = @_root_.one_dimensional_total_variation_odd_edge := rfl
#print axioms Proposition12_12Internal.recovered_4
abbrev one_dimensional_total_variation_odd_edge := @Proposition12_12Internal.recovered_4

@[simp] theorem recovered_5 (i : Fin ((n - 1) / 2)) :
    (one_dimensional_total_variation_odd_edge i).1 = 2 * i.1 + 1 := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_val
  | exact _root_.one_dimensional_total_variation_odd_edge_val (i := i)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_val <;> assumption

#print axioms Proposition12_12Internal.recovered_5
abbrev one_dimensional_total_variation_odd_edge_val := @Proposition12_12Internal.recovered_5

def recovered_6 (lam : PosReal) : En → EReal :=
  fun x ↦
    (((lam : ℝ) *
        ∑ i : Fin (n / 2),
          |D[n] x (one_dimensional_total_variation_even_edge i)| : ℝ) : EReal)

                                                                                               
            

example : @Proposition12_12Internal.recovered_6 = @_root_.one_dimensional_total_variation_even_edge_penalty := rfl
#print axioms Proposition12_12Internal.recovered_6
abbrev one_dimensional_total_variation_even_edge_penalty := @Proposition12_12Internal.recovered_6

@[simp] theorem recovered_7 (lam : PosReal) (x : En) :
    one_dimensional_total_variation_even_edge_penalty lam x =
      (((lam : ℝ) *
          ∑ i : Fin (n / 2),
            |D[n] x (one_dimensional_total_variation_even_edge i)| : ℝ) : EReal) := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_penalty_apply
  | exact _root_.one_dimensional_total_variation_even_edge_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_penalty_apply <;> assumption

#print axioms Proposition12_12Internal.recovered_7
abbrev one_dimensional_total_variation_even_edge_penalty_apply := @Proposition12_12Internal.recovered_7

def recovered_8 (lam : PosReal) : En → EReal :=
  fun x ↦
    (((lam : ℝ) *
        ∑ i : Fin ((n - 1) / 2),
          |D[n] x (one_dimensional_total_variation_odd_edge i)| : ℝ) : EReal)

                                                                                                
         

example : @Proposition12_12Internal.recovered_8 = @_root_.one_dimensional_total_variation_odd_edge_penalty := rfl
#print axioms Proposition12_12Internal.recovered_8
abbrev one_dimensional_total_variation_odd_edge_penalty := @Proposition12_12Internal.recovered_8

@[simp] theorem recovered_9 (lam : PosReal) (x : En) :
    one_dimensional_total_variation_odd_edge_penalty lam x =
      (((lam : ℝ) *
          ∑ i : Fin ((n - 1) / 2),
            |D[n] x (one_dimensional_total_variation_odd_edge i)| : ℝ) : EReal) := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_penalty_apply
  | exact _root_.one_dimensional_total_variation_odd_edge_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_penalty_apply <;> assumption

#print axioms Proposition12_12Internal.recovered_9
abbrev one_dimensional_total_variation_odd_edge_penalty_apply := @Proposition12_12Internal.recovered_9

@[simp] theorem recovered_10 (i : Fin (n / 2)) :
    (one_dimensional_total_variation_edge_left (one_dimensional_total_variation_even_edge i)).1 =
      2 * i.1 := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_left_val
  | exact _root_.one_dimensional_total_variation_even_edge_left_val (i := i)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_left_val <;> assumption

#print axioms Proposition12_12Internal.recovered_10
abbrev one_dimensional_total_variation_even_edge_left_val := @Proposition12_12Internal.recovered_10

@[simp] theorem recovered_11 (i : Fin (n / 2)) :
    (one_dimensional_total_variation_edge_right (one_dimensional_total_variation_even_edge i)).1 =
      2 * i.1 + 1 := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_right_val
  | exact _root_.one_dimensional_total_variation_even_edge_right_val (i := i)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_right_val <;> assumption

#print axioms Proposition12_12Internal.recovered_11
abbrev one_dimensional_total_variation_even_edge_right_val := @Proposition12_12Internal.recovered_11

private def recovered_12 (lam : PosReal) (x : En) (i : Fin (n / 2)) : En :=
  let e := one_dimensional_total_variation_even_edge i
  let l := one_dimensional_total_variation_edge_left e
  let r := one_dimensional_total_variation_edge_right e
  pair_difference_prox_correction lam
      (x l)
      (x r) •
    ((single l (1 : ℝ) : En) - single r (1 : ℝ))

                                                                                                   
                                                                                           

example : @Proposition12_12Internal.recovered_12 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_11.0.evenEdgeProxSummand") := rfl
#print axioms Proposition12_12Internal.recovered_12
abbrev evenEdgeProxSummand := @Proposition12_12Internal.recovered_12

def recovered_13 (lam : PosReal) (x : En) : En :=
  x + ∑ i : Fin (n / 2), evenEdgeProxSummand lam x i

                                                                                                  
                                             

example : @Proposition12_12Internal.recovered_13 = @_root_.one_dimensional_total_variation_even_edge_prox_point := rfl
#print axioms Proposition12_12Internal.recovered_13
abbrev one_dimensional_total_variation_even_edge_prox_point := @Proposition12_12Internal.recovered_13

@[simp] theorem recovered_14 (lam : PosReal) (x : En) :
    one_dimensional_total_variation_even_edge_prox_point lam x =
      x +
        ∑ i : Fin (n / 2),
          let e := one_dimensional_total_variation_even_edge i
          let l := one_dimensional_total_variation_edge_left e
          let r := one_dimensional_total_variation_edge_right e
          pair_difference_prox_correction lam
              (x l)
              (x r) •
            ((single l (1 : ℝ) : En) - single r (1 : ℝ)) := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_prox_point_eq
  | exact _root_.one_dimensional_total_variation_even_edge_prox_point_eq (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_prox_point_eq <;> assumption

#print axioms Proposition12_12Internal.recovered_14
abbrev one_dimensional_total_variation_even_edge_prox_point_eq := @Proposition12_12Internal.recovered_14

def recovered_15 (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  toLp 2 (Fin.cons (p 0) (Fin.cons (p 1) w))

                                                    

example : @Proposition12_12Internal.recovered_15 = @_root_.prepend_pair := rfl
#print axioms Proposition12_12Internal.recovered_15
abbrev prepend_pair := @Proposition12_12Internal.recovered_15

@[simp] theorem recovered_16 (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    prepend_pair p w 0 = p 0 := by
  first
  | exact _root_.prepend_pair_zero
  | exact _root_.prepend_pair_zero (p := p) (w := w)
  | solve | apply _root_.prepend_pair_zero <;> assumption

#print axioms Proposition12_12Internal.recovered_16
abbrev prepend_pair_zero := @Proposition12_12Internal.recovered_16

@[simp] theorem recovered_17 (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    prepend_pair p w 1 = p 1 := by
  first
  | exact _root_.prepend_pair_one
  | exact _root_.prepend_pair_one (p := p) (w := w)
  | solve | apply _root_.prepend_pair_one <;> assumption

#print axioms Proposition12_12Internal.recovered_17
abbrev prepend_pair_one := @Proposition12_12Internal.recovered_17

@[simp] theorem recovered_18 (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    toLp 2 (Fin.tail (Fin.tail (prepend_pair p w))) = w := by
  first
  | exact _root_.prepend_pair_double_tail
  | exact _root_.prepend_pair_double_tail (p := p) (w := w)
  | solve | apply _root_.prepend_pair_double_tail <;> assumption

#print axioms Proposition12_12Internal.recovered_18
abbrev prepend_pair_double_tail := @Proposition12_12Internal.recovered_18

@[simp] theorem recovered_19 (p : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin n)) :
    toLp 2 ![prepend_pair p w 0, prepend_pair p w 1] = p := by
  first
  | exact _root_.prepend_pair_head_pair
  | exact _root_.prepend_pair_head_pair (p := p) (w := w)
  | solve | apply _root_.prepend_pair_head_pair <;> assumption

#print axioms Proposition12_12Internal.recovered_19
abbrev prepend_pair_head_pair := @Proposition12_12Internal.recovered_19

@[simp] theorem recovered_20 (x : EuclideanSpace ℝ (Fin (n + 2))) :
    prepend_pair (toLp 2 ![x 0, x 1]) (toLp 2 (Fin.tail (Fin.tail x))) = x := by
  first
  | exact _root_.prepend_pair_reconstruct
  | exact _root_.prepend_pair_reconstruct (x := x)
  | solve | apply _root_.prepend_pair_reconstruct <;> assumption

#print axioms Proposition12_12Internal.recovered_20
abbrev prepend_pair_reconstruct := @Proposition12_12Internal.recovered_20

theorem recovered_21
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    one_dimensional_total_variation_even_edge_penalty lam x =
      pair_difference_penalty (lam : ℝ) (toLp 2 ![x 0, x 1]) +
        one_dimensional_total_variation_even_edge_penalty lam
          (toLp 2 (Fin.tail (Fin.tail x))) := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_penalty_eq_head_pair_add_tail
  | exact _root_.one_dimensional_total_variation_even_edge_penalty_eq_head_pair_add_tail (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_penalty_eq_head_pair_add_tail <;> assumption

#print axioms Proposition12_12Internal.recovered_21
abbrev one_dimensional_total_variation_even_edge_penalty_eq_head_pair_add_tail := @Proposition12_12Internal.recovered_21

theorem recovered_22
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    one_dimensional_total_variation_even_edge_prox_point lam x =
      toLp 2
        (Fin.cons ((pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 0)
          (Fin.cons ((pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 1)
            (one_dimensional_total_variation_even_edge_prox_point lam
              (toLp 2 (Fin.tail (Fin.tail x)))))) := by
  first
  | exact _root_.OneDimTVEvenEdge.prox_point_eq_cons_pair_prox_point
  | exact _root_.OneDimTVEvenEdge.prox_point_eq_cons_pair_prox_point (lam := lam) (x := x)
  | solve | apply _root_.OneDimTVEvenEdge.prox_point_eq_cons_pair_prox_point <;> assumption

#print axioms Proposition12_12Internal.recovered_22
abbrev one_dimensional_total_variation_even_edge_prox_point_eq_cons_pair_prox_point := @Proposition12_12Internal.recovered_22

theorem recovered_23
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    one_dimensional_total_variation_even_edge_prox_point lam x =
      prepend_pair
        (pair_difference_prox_point (lam : ℝ) (x 0) (x 1))
        (one_dimensional_total_variation_even_edge_prox_point lam
          (toLp 2 (Fin.tail (Fin.tail x)))) := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair
  | exact _root_.one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair <;> assumption

#print axioms Proposition12_12Internal.recovered_23
abbrev one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair := @Proposition12_12Internal.recovered_23

theorem recovered_24
    (x u : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖u - x‖ ^ (2 : ℕ) =
      (u 0 - x 0) ^ (2 : ℕ) + (u 1 - x 1) ^ (2 : ℕ) +
        ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ) := by
  first
  | exact _root_.one_dimensional_total_variation_double_tail_norm_sq_split
  | exact _root_.one_dimensional_total_variation_double_tail_norm_sq_split (x := x) (u := u)
  | solve | apply _root_.one_dimensional_total_variation_double_tail_norm_sq_split <;> assumption

#print axioms Proposition12_12Internal.recovered_24
abbrev one_dimensional_total_variation_double_tail_norm_sq_split := @Proposition12_12Internal.recovered_24

theorem recovered_25
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 2))) :
    proximal_objective (one_dimensional_total_variation_even_edge_penalty lam) x u =
      proximal_objective (pair_difference_penalty (lam : ℝ)) (toLp 2 ![x 0, x 1])
          (toLp 2 ![u 0, u 1]) +
        proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail (Fin.tail x))) (toLp 2 (Fin.tail (Fin.tail u))) := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_proximal_objective_split
  | exact _root_.one_dimensional_total_variation_even_edge_proximal_objective_split (lam := lam) (x := x) (u := u)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_proximal_objective_split <;> assumption

#print axioms Proposition12_12Internal.recovered_25
abbrev one_dimensional_total_variation_even_edge_proximal_objective_split := @Proposition12_12Internal.recovered_25

theorem recovered_26
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 2)))
    (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin n)) :
    proximal_objective (one_dimensional_total_variation_even_edge_penalty lam) x
        (prepend_pair p w) =
      proximal_objective (pair_difference_penalty (lam : ℝ)) (toLp 2 ![x 0, x 1]) p +
        proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail (Fin.tail x))) w := by
  first
  | exact _root_.OneDimTVEvenEdge.proximal_objective_prepend_pair
  | exact _root_.OneDimTVEvenEdge.proximal_objective_prepend_pair (lam := lam) (x := x) (p := p) (w := w)
  | solve | apply _root_.OneDimTVEvenEdge.proximal_objective_prepend_pair <;> assumption

#print axioms Proposition12_12Internal.recovered_26
abbrev one_dimensional_total_variation_even_edge_proximal_objective_prepend_pair := @Proposition12_12Internal.recovered_26

theorem recovered_27
    (lam : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    ∃ r : ℝ, proximal_objective (pair_difference_penalty lam) x u = (r : EReal) := by
  first
  | exact _root_.pair_difference_proximal_objective_eq_coe
  | exact _root_.pair_difference_proximal_objective_eq_coe (lam := lam) (x := x) (u := u)
  | solve | apply _root_.pair_difference_proximal_objective_eq_coe <;> assumption

#print axioms Proposition12_12Internal.recovered_27
abbrev pair_difference_proximal_objective_eq_coe := @Proposition12_12Internal.recovered_27

theorem recovered_28
    (lam : PosReal) (x u : En) :
    ∃ r : ℝ,
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam) x u =
        (r : EReal) := by
  first
  | exact _root_.one_dimensional_total_variation_even_edge_proximal_objective_eq_coe
  | exact _root_.one_dimensional_total_variation_even_edge_proximal_objective_eq_coe (lam := lam) (x := x) (u := u)
  | solve | apply _root_.one_dimensional_total_variation_even_edge_proximal_objective_eq_coe <;> assumption

#print axioms Proposition12_12Internal.recovered_28
abbrev one_dimensional_total_variation_even_edge_proximal_objective_eq_coe := @Proposition12_12Internal.recovered_28

theorem recovered_29
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 2))) :
    u ∈ prox[one_dimensional_total_variation_even_edge_penalty lam] x ↔
      toLp 2 ![u 0, u 1] ∈ prox[pair_difference_penalty (lam : ℝ)] (toLp 2 ![x 0, x 1]) ∧
        toLp 2 (Fin.tail (Fin.tail u)) ∈
          prox[one_dimensional_total_variation_even_edge_penalty lam]
            (toLp 2 (Fin.tail (Fin.tail x))) := by
  first
  | exact _root_.OneDimTVEvenEdge.mem_prox_iff_head_pair_double_tail
  | exact _root_.OneDimTVEvenEdge.mem_prox_iff_head_pair_double_tail (lam := lam) (x := x) (u := u)
  | solve | apply _root_.OneDimTVEvenEdge.mem_prox_iff_head_pair_double_tail <;> assumption

#print axioms Proposition12_12Internal.recovered_29
abbrev mem_prox_one_dimensional_total_variation_even_edge_penalty_iff_head_pair_double_tail := @Proposition12_12Internal.recovered_29

theorem recovered_30
    (lam : PosReal) (x : En) :
    prox[one_dimensional_total_variation_even_edge_penalty lam] x =
      {one_dimensional_total_variation_even_edge_prox_point lam x} := by
  first
  | exact _root_.prox_one_dimensional_total_variation_even_edge_penalty_eq_singleton
  | exact _root_.prox_one_dimensional_total_variation_even_edge_penalty_eq_singleton (lam := lam) (x := x)
  | solve | apply _root_.prox_one_dimensional_total_variation_even_edge_penalty_eq_singleton <;> assumption

#print axioms Proposition12_12Internal.recovered_30
abbrev prox_one_dimensional_total_variation_even_edge_penalty_eq_singleton := @Proposition12_12Internal.recovered_30
end Proposition12_12Internal


private def recovered_31 (lam : PosReal) (x : En) (i : Fin ((n - 1) / 2)) : En :=
  let e := one_dimensional_total_variation_odd_edge i
  let l := one_dimensional_total_variation_edge_left e
  let r := one_dimensional_total_variation_edge_right e
  pair_difference_prox_correction lam
      (x l)
      (x r) •
    ((single l (1 : ℝ) : En) - single r (1 : ℝ))

                                                                                                  
                                                                                                

example : @recovered_31 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_12.0.oddEdgeProxSummand") := rfl
#print axioms recovered_31
abbrev oddEdgeProxSummand := @recovered_31

def recovered_32 (lam : PosReal) (x : En) : En :=
  x + ∑ i : Fin ((n - 1) / 2), oddEdgeProxSummand lam x i

                                                                                                  
             
                                                                  
                               
                                                                                                 
                                            

example : @recovered_32 = @_root_.one_dimensional_total_variation_odd_edge_prox_point := rfl
#print axioms recovered_32
abbrev one_dimensional_total_variation_odd_edge_prox_point := @recovered_32

@[simp] theorem recovered_33 (lam : PosReal) (x : En) :
    one_dimensional_total_variation_odd_edge_prox_point lam x =
      x +
        ∑ i : Fin ((n - 1) / 2),
          let e := one_dimensional_total_variation_odd_edge i
          let l := one_dimensional_total_variation_edge_left e
          let r := one_dimensional_total_variation_edge_right e
          pair_difference_prox_correction lam
              (x l)
              (x r) •
            ((single l (1 : ℝ) : En) - single r (1 : ℝ)) := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_prox_point_eq
  | exact _root_.one_dimensional_total_variation_odd_edge_prox_point_eq (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_prox_point_eq <;> assumption

#print axioms recovered_33
abbrev one_dimensional_total_variation_odd_edge_prox_point_eq := @recovered_33

theorem recovered_34
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_odd_edge_penalty lam x =
      one_dimensional_total_variation_even_edge_penalty lam (toLp 2 (Fin.tail x)) := by
  first
  | exact _root_.odd_edge_penalty_eq_even_edge_penalty_tail
  | exact _root_.odd_edge_penalty_eq_even_edge_penalty_tail (lam := lam) (x := x)
  | solve | apply _root_.odd_edge_penalty_eq_even_edge_penalty_tail <;> assumption

#print axioms recovered_34
abbrev one_dimensional_total_variation_odd_edge_penalty_eq_even_edge_penalty_tail := @recovered_34

theorem recovered_35
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_odd_edge_prox_point lam x =
      toLp 2
        (Fin.cons (x 0)
          (one_dimensional_total_variation_even_edge_prox_point lam
            (toLp 2 (Fin.tail x)))) := by
  first
  | exact _root_.odd_edge_prox_point_eq_cons_even_edge_prox_point
  | exact _root_.odd_edge_prox_point_eq_cons_even_edge_prox_point (lam := lam) (x := x)
  | solve | apply _root_.odd_edge_prox_point_eq_cons_even_edge_prox_point <;> assumption

#print axioms recovered_35
abbrev one_dimensional_total_variation_odd_edge_prox_point_eq_cons_even_edge_prox_point := @recovered_35

@[simp] theorem recovered_36
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_odd_edge_prox_point lam x 0 = x 0 := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_prox_point_zero
  | exact _root_.one_dimensional_total_variation_odd_edge_prox_point_zero (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_prox_point_zero <;> assumption

#print axioms recovered_36
abbrev one_dimensional_total_variation_odd_edge_prox_point_zero := @recovered_36

@[simp] theorem recovered_37
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    toLp 2 (Fin.tail (one_dimensional_total_variation_odd_edge_prox_point lam x)) =
      one_dimensional_total_variation_even_edge_prox_point lam (toLp 2 (Fin.tail x)) := by
  first
  | exact _root_.one_dimensional_total_variation_tail_odd_edge_prox_point
  | exact _root_.one_dimensional_total_variation_tail_odd_edge_prox_point (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_tail_odd_edge_prox_point <;> assumption

#print axioms recovered_37
abbrev one_dimensional_total_variation_tail_odd_edge_prox_point := @recovered_37

theorem recovered_38
    (x u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖u - x‖ ^ (2 : ℕ) =
      (u 0 - x 0) ^ (2 : ℕ) +
        ‖(toLp 2 (Fin.tail u)) - (toLp 2 (Fin.tail x))‖ ^ (2 : ℕ) := by
  first
  | exact _root_.one_dimensional_total_variation_tail_norm_sq_split
  | exact _root_.one_dimensional_total_variation_tail_norm_sq_split (x := x) (u := u)
  | solve | apply _root_.one_dimensional_total_variation_tail_norm_sq_split <;> assumption

#print axioms recovered_38
abbrev one_dimensional_total_variation_tail_norm_sq_split := @recovered_38

theorem recovered_39
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 1))) :
    proximal_objective (one_dimensional_total_variation_odd_edge_penalty lam) x u =
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u)) +
        ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_proximal_objective_split
  | exact _root_.one_dimensional_total_variation_odd_edge_proximal_objective_split (lam := lam) (x := x) (u := u)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_proximal_objective_split <;> assumption

#print axioms recovered_39
abbrev one_dimensional_total_variation_odd_edge_proximal_objective_split := @recovered_39

theorem recovered_40
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    proximal_objective (one_dimensional_total_variation_odd_edge_penalty lam) x
        (toLp 2 (Fin.cons a z)) =
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) z +
        ((((1 / 2 : ℝ) * (a - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_proximal_objective_cons
  | exact _root_.one_dimensional_total_variation_odd_edge_proximal_objective_cons (lam := lam) (x := x) (a := a) (z := z)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_proximal_objective_cons <;> assumption

#print axioms recovered_40
abbrev one_dimensional_total_variation_odd_edge_proximal_objective_cons := @recovered_40

@[simp] theorem recovered_41
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) (z : EuclideanSpace ℝ (Fin n)) :
    proximal_objective (one_dimensional_total_variation_odd_edge_penalty lam) x
        (toLp 2 (Fin.cons (x 0) z)) =
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) z := by
  first
  | exact _root_.one_dimensional_total_variation_odd_edge_proximal_objective_cons_head
  | exact _root_.one_dimensional_total_variation_odd_edge_proximal_objective_cons_head (lam := lam) (x := x) (z := z)
  | solve | apply _root_.one_dimensional_total_variation_odd_edge_proximal_objective_cons_head <;> assumption

#print axioms recovered_41
abbrev one_dimensional_total_variation_odd_edge_proximal_objective_cons_head := @recovered_41

theorem recovered_42
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 1))) :
    u ∈ prox[one_dimensional_total_variation_odd_edge_penalty lam] x ↔
      u 0 = x 0 ∧
        toLp 2 (Fin.tail u) ∈
          prox[one_dimensional_total_variation_even_edge_penalty lam]
            (toLp 2 (Fin.tail x)) := by
  first
  | exact _root_.mem_prox_odd_edge_penalty_iff_head_eq_tail_mem
  | exact _root_.mem_prox_odd_edge_penalty_iff_head_eq_tail_mem (lam := lam) (x := x) (u := u)
  | solve | apply _root_.mem_prox_odd_edge_penalty_iff_head_eq_tail_mem <;> assumption

#print axioms recovered_42
abbrev mem_prox_one_dimensional_total_variation_odd_edge_penalty_iff_head_eq_tail_mem := @recovered_42

theorem recovered_43
    (lam : PosReal) (x : En) :
    prox[one_dimensional_total_variation_odd_edge_penalty lam] x =
      {one_dimensional_total_variation_odd_edge_prox_point lam x} := by
  first
  | exact _root_.prox_one_dimensional_total_variation_odd_edge_penalty_eq_singleton
  | exact _root_.prox_one_dimensional_total_variation_odd_edge_penalty_eq_singleton (lam := lam) (x := x)
  | solve | apply _root_.prox_one_dimensional_total_variation_odd_edge_penalty_eq_singleton <;> assumption

#print axioms recovered_43
abbrev prox_one_dimensional_total_variation_odd_edge_penalty_eq_singleton := @recovered_43
end


end


end Recovery_F_02da74a1c66d4a58283896e1
