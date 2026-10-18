import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Algorithm_14_8.PairBridge
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_100670e6be422ac8492d3e93







universe u

section

variable {E1 : Type u} {E2 : Type u}
variable [NormedAddCommGroup E1] [NormedSpace ℝ E1]
variable [NormedAddCommGroup E2] [NormedSpace ℝ E2]

                                                                                        

abbrev recovered_0
    (f : E1 × E2 → ℝ) :
    ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) → ℝ :=
  fun x ↦ f (x 0, x 1)

                                                                                                

example : @recovered_0 = @_root_.twoBlockAlternatingMinimizationSmoothTerm := rfl
#print axioms recovered_0

abbrev recovered_1
    (g1 : E1 → EReal) (g2 : E2 → EReal) :
    ∀ i : Fin 2, two_block_alternating_minimization_space E1 E2 i → EReal :=
  Fin.cases g1 fun _ ↦ g2

                                                                           

example : @recovered_1 = @_root_.twoBlockAlternatingMinimizationPenalties := rfl
#print axioms recovered_1

abbrev recovered_2
    (XStar : Set (E1 × E2)) :
    Set ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) :=
  {x | (x 0, x 1) ∈ XStar}

                                                                                       
                                                                               

example : @recovered_2 = @_root_.twoBlockAlternatingMinimizationOptimalSet := rfl
#print axioms recovered_2

abbrev recovered_3
    (L1 L2 : PosReal) : NNReal :=
  max (PosReal.toNNReal L1) (PosReal.toNNReal L2)

                                                                                           
                  

example : @recovered_3 = @_root_.twoBlockAlternatingMinimizationGlobalSmoothness := rfl
#print axioms recovered_3

noncomputable abbrev recovered_4
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) :
    E1 → EReal :=
  fun y1 ↦
    sInf <| Set.range fun z2 : E2 ↦
      two_block_alternating_minimization_objective f.toEReal g1 g2 (y1, z2)

                                                                                            
                  

example : @recovered_4 = @_root_.twoBlockX1PartialInfimum := rfl
#print axioms recovered_4

noncomputable abbrev recovered_5
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) :
    E2 → EReal :=
  fun y2 ↦
    sInf <| Set.range fun z1 : E1 ↦
      two_block_alternating_minimization_objective f.toEReal g1 g2 (z1, y2)

                                                                                               
                   

example : @recovered_5 = @_root_.twoBlockX2PartialInfimum := rfl
#print axioms recovered_5

noncomputable abbrev recovered_6
    (f : E1 × E2 → ℝ) (g2 : E2 → EReal) :
    E1 → EReal :=
  fun y1 ↦
    sInf <| Set.range fun z2 : E2 ↦ (((f (y1, z2) : ℝ) : EReal)) + g2 z2

                                                                                                
                   

example : @recovered_6 = @_root_.twoBlockX1InactiveMarginal := rfl
#print axioms recovered_6

noncomputable abbrev recovered_7
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) :
    E2 → EReal :=
  fun y2 ↦
    sInf <| Set.range fun z1 : E1 ↦ (((f (z1, y2) : ℝ) : EReal)) + g1 z1


example : @recovered_7 = @_root_.twoBlockX2InactiveMarginal := rfl
#print axioms recovered_7
omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in

@[simp] theorem recovered_8
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) (y1 : E1) :
    twoBlockX1PartialInfimum f g1 g2 y1 =
      sInf (Set.range fun z2 : E2 ↦
        two_block_alternating_minimization_objective f.toEReal g1 g2 (y1, z2)) := by
  first
  | exact _root_.twoBlockX1PartialInfimum_apply
  | exact _root_.twoBlockX1PartialInfimum_apply (f := f) (g1 := g1) (g2 := g2) (y1 := y1)
  | solve | apply _root_.twoBlockX1PartialInfimum_apply <;> assumption

#print axioms recovered_8
omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in

@[simp] theorem recovered_9
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) (y2 : E2) :
    twoBlockX2PartialInfimum f g1 g2 y2 =
      sInf (Set.range fun z1 : E1 ↦
        two_block_alternating_minimization_objective f.toEReal g1 g2 (z1, y2)) := by
  first
  | exact _root_.twoBlockX2PartialInfimum_apply
  | exact _root_.twoBlockX2PartialInfimum_apply (f := f) (g1 := g1) (g2 := g2) (y2 := y2)
  | solve | apply _root_.twoBlockX2PartialInfimum_apply <;> assumption

#print axioms recovered_9
omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in

@[simp] theorem recovered_10
    (f : E1 × E2 → ℝ) (g2 : E2 → EReal) (y1 : E1) :
    twoBlockX1InactiveMarginal f g2 y1 =
      sInf (Set.range fun z2 : E2 ↦ (((f (y1, z2) : ℝ) : EReal)) + g2 z2) := by
  first
  | exact _root_.twoBlockX1InactiveMarginal_apply
  | exact _root_.twoBlockX1InactiveMarginal_apply (f := f) (g2 := g2) (y1 := y1)
  | solve | apply _root_.twoBlockX1InactiveMarginal_apply <;> assumption

#print axioms recovered_10
omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in

@[simp] theorem recovered_11
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (y2 : E2) :
    twoBlockX2InactiveMarginal f g1 y2 =
      sInf (Set.range fun z1 : E1 ↦ (((f (z1, y2) : ℝ) : EReal)) + g1 z1) := by
  first
  | exact _root_.twoBlockX2InactiveMarginal_apply
  | exact _root_.twoBlockX2InactiveMarginal_apply (f := f) (g1 := g1) (y2 := y2)
  | solve | apply _root_.twoBlockX2InactiveMarginal_apply <;> assumption

#print axioms recovered_11

instance recovered_12 :
    (i : Fin 2) → NormedAddCommGroup (two_block_alternating_minimization_space E1 E2 i)
  | 0 => by
      simpa [two_block_alternating_minimization_space] using
        (inferInstance : NormedAddCommGroup E1)
  | 1 => by
      simpa [two_block_alternating_minimization_space] using
        (inferInstance : NormedAddCommGroup E2)


example : @recovered_12 = @_root_.twoBlockAlternatingMinimizationSpaceNormedAddCommGroup := rfl
#print axioms recovered_12

instance recovered_13 :
    (i : Fin 2) → NormedSpace ℝ (two_block_alternating_minimization_space E1 E2 i)
  | 0 => by
      simpa [two_block_alternating_minimization_space] using
        (inferInstance : NormedSpace ℝ E1)
  | 1 => by
      simpa [two_block_alternating_minimization_space] using
        (inferInstance : NormedSpace ℝ E2)


example : @recovered_13 = @_root_.twoBlockAlternatingMinimizationSpaceNormedSpace := rfl
#print axioms recovered_13
variable {E : Type u} {V : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

                                                                                             
                                                                              

lemma recovered_14
    {h : E × V → ℝ} {q : V → EReal}
    (hh_convex : ConvexOn ℝ Set.univ h)
    (hq_ne_bot : ∀ v : V, q v ≠ ⊥)
    (hq_convex : is_convex_function q) :
    is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal)) + q p.2) := by
  first
  | exact _root_.joint_convex_split_objective_is_convex_function
  | exact _root_.joint_convex_split_objective_is_convex_function (h := h) (q := q) (hh_convex := hh_convex) (hq_ne_bot := hq_ne_bot) (hq_convex := hq_convex)
  | solve | apply _root_.joint_convex_split_objective_is_convex_function <;> assumption

#print axioms recovered_14
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
                                                                                           

lemma recovered_15
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V} {g : Module.Dual ℝ E}
    (hactive_subgrad :
      is_subgradient_at (fun x : E ↦ (((h (x, v0) : ℝ) : EReal))) x0 g) :
    ∀ y : E,
      (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
        ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal) := by
  first
  | exact _root_.active_slice_support_with_frozen_inactive_penalty
  | exact _root_.active_slice_support_with_frozen_inactive_penalty (h := h) (q := q) (x0 := x0) (v0 := v0) (g := g) (hactive_subgrad := hactive_subgrad)
  | solve | apply _root_.active_slice_support_with_frozen_inactive_penalty <;> assumption

#print axioms recovered_15
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
                                                                                            
                      

lemma recovered_16
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V}
    (hzero_subgrad :
      (0 : Module.Dual ℝ V) ∈
        subdifferential (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v) v0) :
    ∀ v : V,
      (((h (x0, v) : ℝ) : EReal)) + q v ≥
        (((h (x0, v0) : ℝ) : EReal)) + q v0 := by
  first
  | exact _root_.inactive_slice_support_of_zero_subgradient
  | exact _root_.inactive_slice_support_of_zero_subgradient (h := h) (q := q) (x0 := x0) (v0 := v0) (hzero_subgrad := hzero_subgrad)
  | solve | apply _root_.inactive_slice_support_of_zero_subgradient <;> assumption

#print axioms recovered_16

lemma recovered_17
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V} {g : Module.Dual ℝ E}
    (hH_convex :
      is_convex_function (fun p : E × V ↦ (((h p : ℝ) : EReal)) + q p.2))
    (hactive_subgrad :
      is_subgradient_at (fun x : E ↦ (((h (x, v0) : ℝ) : EReal))) x0 g)
    (hzero_subgrad :
      (0 : Module.Dual ℝ V) ∈
        subdifferential (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v) v0) :
    (∀ y : E,
      (((h (y, v0) : ℝ) : EReal)) + q v0 ≥
        ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal)) ∧
      ∀ v : V,
        (((h (x0, v) : ℝ) : EReal)) + q v ≥
          (((h (x0, v0) : ℝ) : EReal)) + q v0 := by
  first
  | exact _root_.pair_support_of_active_slice_subgradient_and_inactive_zero_subgradient
  | exact _root_.pair_support_of_active_slice_subgradient_and_inactive_zero_subgradient (h := h) (q := q) (x0 := x0) (v0 := v0) (g := g) (hH_convex := hH_convex) (hactive_subgrad := hactive_subgrad) (hzero_subgrad := hzero_subgrad)
  | solve | apply _root_.pair_support_of_active_slice_subgradient_and_inactive_zero_subgradient <;> assumption

#print axioms recovered_17
end



end Recovery_F_100670e6be422ac8492d3e93
