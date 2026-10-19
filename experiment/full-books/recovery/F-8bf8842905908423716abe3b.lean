import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8bf8842905908423716abe3b

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name














                                                                               

universe u

noncomputable section

section

variable {E : Type u}


private abbrev recovered_0 (g : E → ℝ) : E × ℝ → EReal :=
  fun p ↦ ((g p.1 - p.2 : ℝ) : EReal)

                                                                                             
                                                                                             
                                                                                    
                                                                                           
                                                                                                
                                                                   

                                                                                  
                      

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.epigraph_penalty") := rfl
#print axioms recovered_0
abbrev epigraph_penalty := @recovered_0

theorem recovered_1 (g : E → ℝ) :
    realEpigraph (fun y : E ↦ (g y : EReal)) =
      epigraph_penalty g ⁻¹' Set.Iic (0 : EReal) := by
  first
  | exact _root_.realEpigraph_eq_zero_sublevel
  | exact _root_.realEpigraph_eq_zero_sublevel (g := g)
  | solve | apply _root_.realEpigraph_eq_zero_sublevel <;> assumption

#print axioms recovered_1
abbrev realEpigraph_eq_zero_sublevel := @recovered_1
section

variable [NormedAddCommGroup E]

                                                                                               
                                                                                                 
                                       

abbrev recovered_2 (g : E → ℝ) (x : E) (s : ℝ) : ℝ → EReal :=
  fun lam ↦
    sInf
      ((fun y : E ↦ ((g y - lam - s : ℝ) : EReal)) ''
        prox[fun y : E ↦ (lam : EReal) * (g y : EReal)] x)

                                                                                      

example : @recovered_2 = @_root_.epigraph_projection_residual := rfl
#print axioms recovered_2
abbrev epigraph_projection_residual := @recovered_2

lemma recovered_3 (g : E → ℝ) :
    IsProperExtendedRealFunction (fun y : E ↦ (g y : EReal)) := by
  first
  | exact _root_.real_toEReal_proper
  | exact _root_.real_toEReal_proper (g := g)
  | solve | apply _root_.real_toEReal_proper <;> assumption

#print axioms recovered_3
abbrev real_toEReal_proper := @recovered_3

lemma recovered_4
    (g : E → ℝ) (x : E) (s lam : ℝ) (u : E)
    (hprox : prox[fun y : E ↦ (lam : EReal) * (g y : EReal)] x = {u}) :
    epigraph_projection_residual g x s lam = ((g u - lam - s : ℝ) : EReal) := by
  first
  | exact _root_.epigraph_projection_residual_eq_of_scaled_prox_eq_singleton
  | exact _root_.epigraph_projection_residual_eq_of_scaled_prox_eq_singleton (g := g) (x := x) (s := s) (lam := lam) (u := u) (hprox := hprox)
  | solve | apply _root_.epigraph_projection_residual_eq_of_scaled_prox_eq_singleton <;> assumption

#print axioms recovered_4
abbrev epigraph_projection_residual_eq_of_scaled_prox_eq_singleton := @recovered_4

theorem recovered_5
    (g : E → ℝ) (x : E) (s : ℝ) (hgxs : g x ≤ s) :
    P[realEpigraph (fun y : E ↦ (g y : EReal))] (x, s) = {(x, s)} := by
  first
  | exact _root_.projection_mapping_realEpigraph_eq_singleton_of_mem
  | exact _root_.projection_mapping_realEpigraph_eq_singleton_of_mem (g := g) (x := x) (s := s) (hgxs := hgxs)
  | solve | apply _root_.projection_mapping_realEpigraph_eq_singleton_of_mem <;> assumption

#print axioms recovered_5
abbrev projection_mapping_realEpigraph_eq_singleton_of_mem := @recovered_5
section

variable {ι : Type u} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "EP" => EuclideanSpace ℝ (Option ι)

                                                                                          
                                               

abbrev recovered_6 (x : E) (s : ℝ) : EP :=
  WithLp.toLp (p := (2 : ENNReal)) fun o ↦
    match o with
    | none => s
    | some i => x.ofLp i


example : @recovered_6 = @_root_.euclideanProductPoint := rfl
#print axioms recovered_6
abbrev euclideanProductPoint := @recovered_6

private abbrev recovered_7 (p : EP) : E :=
  WithLp.toLp (p := (2 : ENNReal)) fun i ↦ p.ofLp (some i)


example : @recovered_7 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.euclideanProductBase") := rfl
#print axioms recovered_7
abbrev euclideanProductBase := @recovered_7

private abbrev recovered_8 (p : EP) : ℝ :=
  p.ofLp none

                                                                                                 
                               

example : @recovered_8 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.euclideanProductHeight") := rfl
#print axioms recovered_8
abbrev euclideanProductHeight := @recovered_8

private abbrev recovered_9 (g : E → ℝ) : EP → EReal :=
  fun p ↦ ((g (euclideanProductBase p) - euclideanProductHeight p : ℝ) : EReal)

                                                                                             
                                                                      

example : @recovered_9 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.euclidean_epigraph_penalty") := rfl
#print axioms recovered_9
abbrev euclidean_epigraph_penalty := @recovered_9

private abbrev recovered_10
    (g : E → ℝ) (x : E) (s : ℝ) : ℝ → EReal :=
  level_set_projection_residual (euclidean_epigraph_penalty g) 0 (euclideanProductPoint x s)

                                                                                          

example : @recovered_10 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.euclidean_epigraph_projection_residual") := rfl
#print axioms recovered_10
abbrev euclidean_epigraph_projection_residual := @recovered_10

@[simp] lemma recovered_11 (x : E) (s : ℝ) :
    euclideanProductBase (euclideanProductPoint x s) = x := by
  first
  | exact _root_.euclideanProductBase_point
  | exact _root_.euclideanProductBase_point (x := x) (s := s)
  | solve | apply _root_.euclideanProductBase_point <;> assumption

#print axioms recovered_11
abbrev euclideanProductBase_point := @recovered_11

@[simp] lemma recovered_12 (x : E) (s : ℝ) :
    euclideanProductHeight (euclideanProductPoint x s) = s := by
  first
  | exact _root_.euclideanProductHeight_point
  | exact _root_.euclideanProductHeight_point (x := x) (s := s)
  | solve | apply _root_.euclideanProductHeight_point <;> assumption

#print axioms recovered_12
abbrev euclideanProductHeight_point := @recovered_12

@[simp] lemma recovered_13 (p q : EP) :
    euclideanProductBase (p + q) = euclideanProductBase p + euclideanProductBase q := by
  first
  | exact _root_.euclideanProductBase_add
  | exact _root_.euclideanProductBase_add (p := p) (q := q)
  | solve | apply _root_.euclideanProductBase_add <;> assumption

#print axioms recovered_13
abbrev euclideanProductBase_add := @recovered_13

@[simp] lemma recovered_14 (a : ℝ) (p : EP) :
    euclideanProductBase (a • p) = a • euclideanProductBase p := by
  first
  | exact _root_.euclideanProductBase_smul
  | exact _root_.euclideanProductBase_smul (a := a) (p := p)
  | solve | apply _root_.euclideanProductBase_smul <;> assumption

#print axioms recovered_14
abbrev euclideanProductBase_smul := @recovered_14

@[simp] lemma recovered_15 (p q : EP) :
    euclideanProductHeight (p + q) = euclideanProductHeight p + euclideanProductHeight q := by
  first
  | exact _root_.euclideanProductHeight_add
  | exact _root_.euclideanProductHeight_add (p := p) (q := q)
  | solve | apply _root_.euclideanProductHeight_add <;> assumption

#print axioms recovered_15
abbrev euclideanProductHeight_add := @recovered_15

@[simp] lemma recovered_16 (a : ℝ) (p : EP) :
    euclideanProductHeight (a • p) = a * euclideanProductHeight p := by
  first
  | exact _root_.euclideanProductHeight_smul
  | exact _root_.euclideanProductHeight_smul (a := a) (p := p)
  | solve | apply _root_.euclideanProductHeight_smul <;> assumption

#print axioms recovered_16
abbrev euclideanProductHeight_smul := @recovered_16

def recovered_17 (g : E → ℝ) : Set EP :=
  {p | g (euclideanProductBase p) ≤ euclideanProductHeight p}

                                                                                        
             

example : @recovered_17 = @_root_.euclideanRealEpigraph := rfl
#print axioms recovered_17
abbrev euclideanRealEpigraph := @recovered_17

@[simp] theorem recovered_18 (g : E → ℝ) (x : E) (s : ℝ) :
    euclideanProductPoint x s ∈ euclideanRealEpigraph g ↔ g x ≤ s := by
  first
  | exact _root_.mem_euclideanRealEpigraph_point_iff
  | exact _root_.mem_euclideanRealEpigraph_point_iff (g := g) (x := x) (s := s)
  | solve | apply _root_.mem_euclideanRealEpigraph_point_iff <;> assumption

#print axioms recovered_18
abbrev mem_euclideanRealEpigraph_point_iff := @recovered_18

theorem recovered_19 (g : E → ℝ) :
    euclideanRealEpigraph g =
      euclidean_epigraph_penalty g ⁻¹' Set.Iic (0 : EReal) := by
  first
  | exact _root_.euclideanRealEpigraph_eq_zero_sublevel
  | exact _root_.euclideanRealEpigraph_eq_zero_sublevel (g := g)
  | solve | apply _root_.euclideanRealEpigraph_eq_zero_sublevel <;> assumption

#print axioms recovered_19
abbrev euclideanRealEpigraph_eq_zero_sublevel := @recovered_19

theorem recovered_20
    (g : E → ℝ) (x : E) (s : ℝ) (hgxs : g x ≤ s) :
    P[euclideanRealEpigraph g] (euclideanProductPoint x s) = {euclideanProductPoint x s} := by
  first
  | exact _root_.projection_mapping_euclideanRealEpigraph_eq_singleton_of_mem
  | exact _root_.projection_mapping_euclideanRealEpigraph_eq_singleton_of_mem (g := g) (x := x) (s := s) (hgxs := hgxs)
  | solve | apply _root_.projection_mapping_euclideanRealEpigraph_eq_singleton_of_mem <;> assumption

#print axioms recovered_20
abbrev projection_mapping_euclideanRealEpigraph_eq_singleton_of_mem := @recovered_20

lemma recovered_21
    (g : E → ℝ) (hg_convex : ConvexOn ℝ Set.univ g) :
    IsProperExtendedRealFunction (euclidean_epigraph_penalty g) ∧
      LowerSemicontinuous (euclidean_epigraph_penalty g) ∧
      is_convex_function (euclidean_epigraph_penalty g) := by
  first
  | exact _root_.euclidean_epigraph_penalty_proper_closed_convex
  | exact _root_.euclidean_epigraph_penalty_proper_closed_convex (g := g) (hg_convex := hg_convex)
  | solve | apply _root_.euclidean_epigraph_penalty_proper_closed_convex <;> assumption

#print axioms recovered_21
abbrev euclidean_epigraph_penalty_proper_closed_convex := @recovered_21

lemma recovered_22
    (g : E → ℝ) (hg_convex : ConvexOn ℝ Set.univ g) (x : E) (s : ℝ) :
    AntitoneOn (euclidean_epigraph_projection_residual g x s) (Set.Ici 0) := by
  first
  | exact _root_.euclidean_epigraph_projection_residual_antitoneOn_nonneg
  | exact _root_.euclidean_epigraph_projection_residual_antitoneOn_nonneg (g := g) (hg_convex := hg_convex) (x := x) (s := s)
  | solve | apply _root_.euclidean_epigraph_projection_residual_antitoneOn_nonneg <;> assumption

#print axioms recovered_22
abbrev euclidean_epigraph_projection_residual_antitoneOn_nonneg := @recovered_22

private noncomputable abbrev recovered_23 : EP →L[ℝ] E :=
  { toLinearMap :=
      { toFun := euclideanProductBase
        map_add' := euclideanProductBase_add
        map_smul' := euclideanProductBase_smul }
    cont := by
                                                                        
      change Continuous
        (fun p : EP ↦ WithLp.toLp (p := (2 : ENNReal)) fun i ↦ p.ofLp (some i))
      fun_prop }

                                                                                                

example : @recovered_23 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.euclideanProductBaseLinear") := rfl
#print axioms recovered_23
noncomputable abbrev euclideanProductBaseLinear := @recovered_23

private noncomputable abbrev recovered_24 : EP →ᴬ[ℝ] E :=
  euclideanProductBaseLinear.toContinuousAffineMap

                                                                             

example : @recovered_24 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.euclideanProductBaseAffine") := rfl
#print axioms recovered_24
noncomputable abbrev euclideanProductBaseAffine := @recovered_24

private noncomputable abbrev recovered_25 : E →L[ℝ] EP :=
  ContinuousLinearMap.adjoint euclideanProductBaseLinear

                                                                                                   

example : @recovered_25 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36.0.euclideanProductBaseAdjoint") := rfl
#print axioms recovered_25
noncomputable abbrev euclideanProductBaseAdjoint := @recovered_25

@[simp] lemma recovered_26 (p : EP) :
    euclideanProductBaseLinear p = euclideanProductBase p := by
  first
  | exact _root_.euclideanProductBaseLinear_apply
  | exact _root_.euclideanProductBaseLinear_apply (p := p)
  | solve | apply _root_.euclideanProductBaseLinear_apply <;> assumption

#print axioms recovered_26
abbrev euclideanProductBaseLinear_apply := @recovered_26

@[simp] lemma recovered_27 :
    euclideanProductBase (EuclideanSpace.basisFun (Option ι) ℝ none) = 0 := by
  first
  | exact _root_.euclideanProductBase_basisFun_none
  | solve | apply _root_.euclideanProductBase_basisFun_none <;> assumption

#print axioms recovered_27
abbrev euclideanProductBase_basisFun_none := @recovered_27

@[simp] lemma recovered_28 (i : ι) :
    euclideanProductBase (EuclideanSpace.basisFun (Option ι) ℝ (some i)) =
      EuclideanSpace.basisFun ι ℝ i := by
  first
  | exact _root_.euclideanProductBase_basisFun_some
  | exact _root_.euclideanProductBase_basisFun_some (i := i)
  | solve | apply _root_.euclideanProductBase_basisFun_some <;> assumption

#print axioms recovered_28
abbrev euclideanProductBase_basisFun_some := @recovered_28

@[simp] lemma recovered_29 (y : E) :
    euclideanProductBaseAdjoint y = euclideanProductPoint y 0 := by
  first
  | exact _root_.euclideanProductBaseLinear_adjoint_apply
  | exact _root_.euclideanProductBaseLinear_adjoint_apply (y := y)
  | solve | apply _root_.euclideanProductBaseLinear_adjoint_apply <;> assumption

#print axioms recovered_29
abbrev euclideanProductBaseLinear_adjoint_apply := @recovered_29

@[simp] lemma recovered_30 :
    euclideanProductBaseAffine.contLinear ∘L euclideanProductBaseAdjoint =
      (1 : ℝ) • (1 : E →L[ℝ] E) := by
  first
  | exact _root_.euclideanProductBaseAffine_isotropic
  | solve | apply _root_.euclideanProductBaseAffine_isotropic <;> assumption

#print axioms recovered_30
abbrev euclideanProductBaseAffine_isotropic := @recovered_30

lemma recovered_31
    (x : E) (s : ℝ) (lam : PosReal) :
    euclideanProductPoint x s -
        (-(lam : ℝ) • EuclideanSpace.basisFun (Option ι) ℝ none) =
      euclideanProductPoint x (s + (lam : ℝ)) := by
  first
  | exact _root_.euclideanProductPoint_sub_neg_smul_vertical_basis
  | exact _root_.euclideanProductPoint_sub_neg_smul_vertical_basis (x := x) (s := s) (lam := lam)
  | solve | apply _root_.euclideanProductPoint_sub_neg_smul_vertical_basis <;> assumption

#print axioms recovered_31
abbrev euclideanProductPoint_sub_neg_smul_vertical_basis := @recovered_31

lemma recovered_32 (x z : E) (t : ℝ) :
    euclideanProductPoint x t +
        euclideanProductBaseAdjoint (z - x) =
      euclideanProductPoint z t := by
  first
  | exact _root_.euclideanProductBase_affine_transport
  | exact _root_.euclideanProductBase_affine_transport (x := x) (z := z) (t := t)
  | solve | apply _root_.euclideanProductBase_affine_transport <;> assumption

#print axioms recovered_32
abbrev euclideanProductBase_affine_transport := @recovered_32

lemma recovered_33 (g : E → ℝ) (lam : PosReal) :
    IsProperExtendedRealFunction (fun y : E ↦ ((lam : ℝ) : EReal) * (g y : EReal)) := by
  first
  | exact _root_.scaled_real_function_proper
  | exact _root_.scaled_real_function_proper (g := g) (lam := lam)
  | solve | apply _root_.scaled_real_function_proper <;> assumption

#print axioms recovered_33
abbrev scaled_real_function_proper := @recovered_33

lemma recovered_34
    (g : E → ℝ) (lam : PosReal) :
    ((lam : EReal) • euclidean_epigraph_penalty g) =
      (fun p : EP ↦ ((lam : ℝ) : EReal) * (g (euclideanProductBase p) : EReal)) +
        fun p : EP ↦
          ((-inner ℝ ((lam : ℝ) • EuclideanSpace.basisFun (Option ι) ℝ none) p : ℝ) : EReal) := by
  first
  | exact _root_.euclidean_epigraph_penalty_scaled_split
  | exact _root_.euclidean_epigraph_penalty_scaled_split (g := g) (lam := lam)
  | solve | apply _root_.euclidean_epigraph_penalty_scaled_split <;> assumption

#print axioms recovered_34
abbrev euclidean_epigraph_penalty_scaled_split := @recovered_34

lemma recovered_35
    (g : E → ℝ) (x : E) (s : ℝ) (lam : PosReal) :
    prox[((lam : EReal) • euclidean_epigraph_penalty g)] (euclideanProductPoint x s) =
      (fun y : E ↦ euclideanProductPoint y (s + (lam : ℝ))) ''
        prox[fun y : E ↦ ((lam : ℝ) : EReal) * (g y : EReal)] x := by
  first
  | exact _root_.prox_scaled_euclidean_epigraph_penalty_eq_lifted_scaled_prox
  | exact _root_.prox_scaled_euclidean_epigraph_penalty_eq_lifted_scaled_prox (g := g) (x := x) (s := s) (lam := lam)
  | solve | apply _root_.prox_scaled_euclidean_epigraph_penalty_eq_lifted_scaled_prox <;> assumption

#print axioms recovered_35
abbrev prox_scaled_euclidean_epigraph_penalty_eq_lifted_scaled_prox := @recovered_35

lemma recovered_36
    (g : E → ℝ) (x : E) (s : ℝ) (lam : PosReal) :
    euclidean_epigraph_projection_residual g x s (lam : ℝ) =
      epigraph_projection_residual g x s (lam : ℝ) := by
  first
  | exact _root_.euclidean_epigraph_projection_residual_eq_public_residual_of_pos
  | exact _root_.euclidean_epigraph_projection_residual_eq_public_residual_of_pos (g := g) (x := x) (s := s) (lam := lam)
  | solve | apply _root_.euclidean_epigraph_projection_residual_eq_public_residual_of_pos <;> assumption

#print axioms recovered_36
abbrev euclidean_epigraph_projection_residual_eq_public_residual_of_pos := @recovered_36

theorem recovered_37
    (g : E → ℝ) (hg_convex : ConvexOn ℝ Set.univ g) (x : E) (s : ℝ) (hgxs : s < g x)
    (lam : PosReal) (hψ : epigraph_projection_residual g x s (lam : ℝ) = 0) :
    P[euclideanRealEpigraph g] (euclideanProductPoint x s) =
      (fun y : E ↦ euclideanProductPoint y (s + (lam : ℝ))) ''
        prox[fun y : E ↦ ((lam : ℝ) : EReal) * (g y : EReal)] x := by
  first
  | exact _root_.projection_mapping_realEpigraph_eq_lifted_scaled_prox_of_root
  | exact _root_.projection_mapping_realEpigraph_eq_lifted_scaled_prox_of_root (g := g) (hg_convex := hg_convex) (x := x) (s := s) (hgxs := hgxs) (lam := lam) (hψ := hψ)
  | solve | apply _root_.projection_mapping_realEpigraph_eq_lifted_scaled_prox_of_root <;> assumption

#print axioms recovered_37
abbrev projection_mapping_realEpigraph_eq_lifted_scaled_prox_of_root := @recovered_37

theorem recovered_38
    (g : E → ℝ) (hg_convex : ConvexOn ℝ Set.univ g) (x : E) (s : ℝ) (lam : ℝ)
    (hactive : s < g x → 0 < lam ∧ epigraph_projection_residual g x s lam = 0) :
    P[euclideanRealEpigraph g] (euclideanProductPoint x s) =
      if hgxs : g x ≤ s then
        {euclideanProductPoint x s}
      else
        (fun y : E ↦ euclideanProductPoint y (s + lam)) ''
          prox[fun y : E ↦ (lam : EReal) * (g y : EReal)] x := by
  first
  | exact _root_.projection_mapping_realEpigraph_eq_piecewise_lifted_scaled_prox
  | exact _root_.projection_mapping_realEpigraph_eq_piecewise_lifted_scaled_prox (g := g) (hg_convex := hg_convex) (x := x) (s := s) (lam := lam) (hactive := hactive)
  | solve | apply _root_.projection_mapping_realEpigraph_eq_piecewise_lifted_scaled_prox <;> assumption

#print axioms recovered_38
abbrev projection_mapping_realEpigraph_eq_piecewise_lifted_scaled_prox := @recovered_38
end

section

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                         
                                                     

lemma recovered_39
    (g : E → ℝ) (hg_convex : ConvexOn ℝ Set.univ g) :
    IsProperExtendedRealFunction (fun y : E ↦ (g y : EReal)) ∧
      LowerSemicontinuous (fun y : E ↦ (g y : EReal)) ∧
      is_convex_function (fun y : E ↦ (g y : EReal)) := by
  first
  | exact _root_.real_toEReal_proper_closed_convex
  | exact _root_.real_toEReal_proper_closed_convex (g := g) (hg_convex := hg_convex)
  | solve | apply _root_.real_toEReal_proper_closed_convex <;> assumption

#print axioms recovered_39
abbrev real_toEReal_proper_closed_convex := @recovered_39

theorem recovered_40
    (g : E → ℝ) (hg_convex : ConvexOn ℝ Set.univ g) (x : E) (s : ℝ) :
    AntitoneOn (epigraph_projection_residual g x s) (Set.Ici 0) := by
  first
  | exact _root_.epigraph_projection_residual_antitoneOn_nonneg
  | exact _root_.epigraph_projection_residual_antitoneOn_nonneg (g := g) (hg_convex := hg_convex) (x := x) (s := s)
  | solve | apply _root_.epigraph_projection_residual_antitoneOn_nonneg <;> assumption

#print axioms recovered_40
abbrev epigraph_projection_residual_antitoneOn_nonneg := @recovered_40
end

end


end

end


end Recovery_F_8bf8842905908423716abe3b
