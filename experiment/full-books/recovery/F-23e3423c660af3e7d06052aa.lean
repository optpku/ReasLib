import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_23e3423c660af3e7d06052aa




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Example 6.17 is `source-facing`: the public content is the proximal formula for the rank-one
penalty `u ↦ |⟪a, u⟫|`, stated directly on the chapter owner `prox[...]`. Domain sampling against
Lemma 6.5, Proposition 6.2.2, and Theorem 6.15 shows that the primitive source data are the
vector `a`, its nonzeroness needed for the displayed denominator `‖a‖²`, and the evaluation point
`x`. The `core/canonical` owners are the rank-one functional `innerSL ℝ a`, the scalar penalty
`absolute_value_penalty 1`, and the affine-composition transport theorem
`proximal_mapping_precompose_continuousAffineMap`; properness of `absolute_value_penalty 1` is
derived proof data rather than primitive public data. The displayed correction term remains the
source-facing textbook singleton formula, obtained by specializing those owners rather than by
introducing a parallel local wrapper. -/

/-  Evaluating the canonical rank-one absolute-value penalty owner gives the textbook scalar
formula `u ↦ |⟪a, u⟫|`. -/

@[simp] theorem recovered_0 (a u : E) :
    (absolute_value_penalty 1 ∘ innerSL ℝ a) u = ((|⟪a, u⟫| : ℝ) : EReal) := by
  first
  | exact _root_.absolute_value_penalty_one_comp_innerSL_apply
  | exact _root_.absolute_value_penalty_one_comp_innerSL_apply (a := a) (u := u)
  | solve | apply _root_.absolute_value_penalty_one_comp_innerSL_apply <;> assumption

#print axioms recovered_0

def recovered_1 (a x : E) (α z : ℝ) : E :=
  x + (((z - ⟪a, x⟫) / α) • a)

/-  Helper for Example 6.17: the canonical rank-one section sends the scalar coordinate `z`
back to a point whose inner product with `a` is exactly `z`. -/

example : @recovered_1 = @_root_.rank_one_section := rfl
#print axioms recovered_1

lemma recovered_2 (a x : E) (ha : a ≠ 0) (z : ℝ) :
    ⟪a, rank_one_section a x (‖a‖ ^ 2) z⟫ = z := by
  first
  | exact _root_.inner_rank_one_section_eq
  | exact _root_.inner_rank_one_section_eq (a := a) (x := x) (ha := ha) (z := z)
  | solve | apply _root_.inner_rank_one_section_eq <;> assumption

#print axioms recovered_2

lemma recovered_3 (a x u : E) (ha : a ≠ 0) :
    ‖u - x‖ ^ (2 : ℕ) =
      ‖rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ - x‖ ^ (2 : ℕ) +
        ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ) := by
  first
  | exact _root_.rank_one_section_norm_sq_split
  | exact _root_.rank_one_section_norm_sq_split (a := a) (x := x) (u := u) (ha := ha)
  | solve | apply _root_.rank_one_section_norm_sq_split <;> assumption

#print axioms recovered_3

lemma recovered_4 (a x : E) (ha : a ≠ 0) (z : ℝ) :
    proximal_objective (absolute_value_penalty (‖a‖ ^ 2)) ⟪a, x⟫ z =
      (((‖a‖ ^ 2 : ℝ) : EReal) *
        proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
          (rank_one_section a x (‖a‖ ^ 2) z)) := by
  first
  | exact _root_.proximal_objective_abs_inner_on_section
  | exact _root_.proximal_objective_abs_inner_on_section (a := a) (x := x) (ha := ha) (z := z)
  | solve | apply _root_.proximal_objective_abs_inner_on_section <;> assumption

#print axioms recovered_4

lemma recovered_5 (a x u : E) (ha : a ≠ 0) :
    proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x u =
      proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
        (rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫) +
      (((((1 / 2 : ℝ) * ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ)) : ℝ)) :
        EReal) := by
  first
  | exact _root_.proximal_objective_abs_inner_split
  | exact _root_.proximal_objective_abs_inner_split (a := a) (x := x) (u := u) (ha := ha)
  | solve | apply _root_.proximal_objective_abs_inner_split <;> assumption

#print axioms recovered_5

lemma recovered_6 (a x u : E) (ha : a ≠ 0) :
    proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x
        (rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫) ≤
      proximal_objective (absolute_value_penalty 1 ∘ innerSL ℝ a) x u := by
  first
  | exact _root_.rank_one_section_objective_le
  | exact _root_.rank_one_section_objective_le (a := a) (x := x) (u := u) (ha := ha)
  | solve | apply _root_.rank_one_section_objective_le <;> assumption

#print axioms recovered_6

lemma recovered_7 (a x u : E) (ha : a ≠ 0)
    (hu : u ∈ prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x) :
    ⟪a, u⟫ ∈ prox[absolute_value_penalty (‖a‖ ^ 2)] ⟪a, x⟫ := by
  first
  | exact _root_.pullback_minimizer_maps_to_scalar_minimizer
  | exact _root_.pullback_minimizer_maps_to_scalar_minimizer (a := a) (x := x) (u := u) (ha := ha) (hu := hu)
  | solve | apply _root_.pullback_minimizer_maps_to_scalar_minimizer <;> assumption

#print axioms recovered_7

lemma recovered_8 (a x u : E) (ha : a ≠ 0)
    (hu : u ∈ prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x) :
    u = rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ := by
  first
  | exact _root_.pullback_minimizer_eq_rank_one_section
  | exact _root_.pullback_minimizer_eq_rank_one_section (a := a) (x := x) (u := u) (ha := ha) (hu := hu)
  | solve | apply _root_.pullback_minimizer_eq_rank_one_section <;> assumption

#print axioms recovered_8

lemma recovered_9 (a x : E) (ha : a ≠ 0) (z : ℝ)
    (hz : z ∈ prox[absolute_value_penalty (‖a‖ ^ 2)] ⟪a, x⟫) :
    rank_one_section a x (‖a‖ ^ 2) z ∈ prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x := by
  first
  | exact _root_.scalar_minimizer_lifts_to_pullback_minimizer
  | exact _root_.scalar_minimizer_lifts_to_pullback_minimizer (a := a) (x := x) (ha := ha) (z := z) (hz := hz)
  | solve | apply _root_.scalar_minimizer_lifts_to_pullback_minimizer <;> assumption

#print axioms recovered_9

theorem recovered_10 (a x : E) (ha : a ≠ 0) :
    prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x =
      (fun z : ℝ ↦ rank_one_section a x (‖a‖ ^ 2) z) ''
        prox[absolute_value_penalty (‖a‖ ^ 2)] ⟪a, x⟫ := by
  first
  | exact _root_.prox_abs_inner_eq_image_scalar_prox
  | exact _root_.prox_abs_inner_eq_image_scalar_prox (a := a) (x := x) (ha := ha)
  | solve | apply _root_.prox_abs_inner_eq_image_scalar_prox <;> assumption

#print axioms recovered_10

theorem recovered_11
    (a x : E) (ha : a ≠ 0) :
    prox[absolute_value_penalty 1 ∘ innerSL ℝ a] x =
      {x + (((𝒯[‖a‖ ^ 2] ⟪a, x⟫ - ⟪a, x⟫) / ‖a‖ ^ 2) • a)} := by
  first
  | exact _root_.prox_abs_inner_eq_singleton_soft_thresholding_correction
  | exact _root_.prox_abs_inner_eq_singleton_soft_thresholding_correction (a := a) (x := x) (ha := ha)
  | solve | apply _root_.prox_abs_inner_eq_singleton_soft_thresholding_correction <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_23e3423c660af3e7d06052aa
