import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_76c1cfca49686d9db39f3adf



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

open Metric

variable {α : Type u} [PseudoMetricSpace α]
variable {ι : Type v} [Finite ι] [Nonempty ι]

/- Lemma 8.20 is `source-facing`: the textbook function is the maximum of finitely many
distance-to-set functions. The canonical owner for each summand is `Metric.infDist`, and the
clean finite-family owner is their pointwise supremum over a finite nonempty index type. -/

/-  The function `x ↦ max_i d_{S_i}(x)` associated with a finite nonempty family of sets. -/

noncomputable def recovered_0 (S : ι → Set α) : α → ℝ :=
  fun x ↦ ⨆ i, Metric.infDist x (S i)

-- Proof sketch: unfold `max_distance_to_sets`; the statement is the defining equation written in
-- the source-facing `d_{S_i}` notation.

example : @recovered_0 = @_root_.max_distance_to_sets := rfl
#print axioms recovered_0
omit [Finite ι] [Nonempty ι] in
/-  The owner `max_distance_to_sets` is the pointwise supremum of the individual distance
functions `x ↦ d_{S_i}(x)`. -/

theorem recovered_1 (S : ι → Set α) (x : α) :
    max_distance_to_sets S x = ⨆ i, Metric.infDist x (S i) := by
  first
  | exact _root_.max_distance_to_sets_eq_iSup
  | solve | apply _root_.max_distance_to_sets_eq_iSup <;> assumption

#print axioms recovered_1
omit [Finite ι] in
/-  Helper for Lemma 8.20: on a finite nonempty index type, the supremum defining
`max_distance_to_sets` is the finite maximum over `Finset.univ`. -/

lemma recovered_2 (S : ι → Set α) [Fintype ι] (x : α) :
    max_distance_to_sets S x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)) := by
  first
  | exact _root_.max_distance_to_sets_eq_sup'_univ
  | solve | apply _root_.max_distance_to_sets_eq_sup'_univ <;> assumption

#print axioms recovered_2

lemma recovered_3 (S : ι → Set α) (x y : α) :
    max_distance_to_sets S x ≤ max_distance_to_sets S y + dist x y := by
  first
  | exact _root_.max_distance_to_sets_le_add_dist
  | solve | apply _root_.max_distance_to_sets_le_add_dist <;> assumption

#print axioms recovered_3

theorem recovered_4 (S : ι → Set α) :
    LipschitzWith 1 (max_distance_to_sets S) := by
  first
  | exact _root_.lipschitzWith_max_distance_to_sets
  | solve | apply _root_.lipschitzWith_max_distance_to_sets <;> assumption

#print axioms recovered_4
end



end Recovery_F_76c1cfca49686d9db39f3adf
