import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Proposition_10_59
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1c8ee0defd433f51db8ef05c




local notation "Λ[" a "]" => primalCounterparts a

-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Proposition 10.59 is `source-facing` in the Chapter 10 dual-norm-attainment API.

Domain sampling:
- source-facing owner: `Λ[·] = primalCounterparts` from Lemma 10.61;
- source-facing characterization: `mem_primalCounterparts_iff` from Definition 10.63;
- derived owner API: `norm_eq_one_of_mem_primalCounterparts` and
  `apply_eq_norm_of_mem_primalCounterparts` from Lemma 10.61;
- ambient canonical map: `toDualMap` from the Riesz representation API.

The primitive data are only the vector `a : E`. The source proposition is therefore best stated
directly on the existing Chapter 10 owner `Λ[toDualMap ℝ E a]`, with the normalized vector formula
proved from the owner lemmas and the equality case in Cauchy-Schwarz, rather than by introducing a
separate Euclidean-subdifferential bridge theorem as a second public layer. -/

-- Proof sketch: membership of `x` in `Λ[toDualMap ℝ E a]` gives `‖x‖ = 1` and
-- `⟪a, x⟫ = ‖a‖` via the owner lemmas `norm_eq_one_of_mem_primalCounterparts` and
-- `apply_eq_norm_of_mem_primalCounterparts`. This is the equality case of Cauchy-Schwarz, so
-- `x` must be the positive normalized multiple `‖a‖⁻¹ • a`. The converse is immediate from
-- `‖toDualMap ℝ E a‖ = ‖a‖` and the defining inequalities of `Λ[·]`.
/-  Helper for Proposition 10.59: the normalized nonzero vector has Euclidean norm `1`. -/

lemma recovered_0
    {a : E} (ha : a ≠ 0) :
    ‖‖a‖⁻¹ • a‖ = 1 := by
  first
  | exact _root_.normalized_norm_eq_one
  | exact _root_.normalized_norm_eq_one (a := a) (ha := ha)
  | solve | apply _root_.normalized_norm_eq_one <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a : E} (ha : a ≠ 0) :
    (‖a‖⁻¹ • a) ∈ Λ[toDualMap ℝ E a] := by
  first
  | exact _root_.normalized_toDualMap_mem_primalCounterparts
  | exact _root_.normalized_toDualMap_mem_primalCounterparts (a := a) (ha := ha)
  | solve | apply _root_.normalized_toDualMap_mem_primalCounterparts <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a x : E} (ha : a ≠ 0) (hx : x ∈ Λ[toDualMap ℝ E a]) :
    inner ℝ (‖a‖⁻¹ • a) x = 1 := by
  first
  | exact _root_.normalized_inner_eq_one_of_mem_primalCounterparts
  | exact _root_.normalized_inner_eq_one_of_mem_primalCounterparts (a := a) (x := x) (ha := ha) (hx := hx)
  | solve | apply _root_.normalized_inner_eq_one_of_mem_primalCounterparts <;> assumption

#print axioms recovered_2

lemma recovered_3
    {a x : E} (ha : a ≠ 0) (hx : x ∈ Λ[toDualMap ℝ E a]) :
    x = ‖a‖⁻¹ • a := by
  first
  | exact _root_.eq_normalized_of_mem_primalCounterparts_toDualMap
  | exact _root_.eq_normalized_of_mem_primalCounterparts_toDualMap (a := a) (x := x) (ha := ha) (hx := hx)
  | solve | apply _root_.eq_normalized_of_mem_primalCounterparts_toDualMap <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a : E} (ha : a ≠ 0) :
    Λ[toDualMap ℝ E a] = ({‖a‖⁻¹ • a} : Set E) := by
  first
  | exact _root_.primalCounterparts_toDualMap_eq_singleton_normalized
  | exact _root_.primalCounterparts_toDualMap_eq_singleton_normalized (a := a) (ha := ha)
  | solve | apply _root_.primalCounterparts_toDualMap_eq_singleton_normalized <;> assumption

#print axioms recovered_4
end



end Recovery_F_1c8ee0defd433f51db8ef05c
