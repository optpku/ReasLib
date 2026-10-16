import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_092690d3656508f3e16db4e2




-- Declarations for this item will be appended below by the statement pipeline.

universe u v

section

variable {E : Type u} {ι : Type v} [PseudoMetricSpace E] [Fintype ι] [Nonempty ι]

/-  The pointwise maximum of the distances to the sets in a finite family. -/

noncomputable def recovered_0 (S : ι → Set E) : E → ℝ :=
  fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i))

/-  Helper for Proposition 8.1: the local max-distance objective is exactly the Chapter 8 owner
`convex_feasibility_max_distance`. -/

example : @recovered_0 = @_root_.max_infDist_to_family := rfl
#print axioms recovered_0

theorem recovered_1 (S : ι → Set E) :
    max_infDist_to_family S = convex_feasibility_max_distance S := by
  first
  | exact _root_.max_infDist_to_family_eq_convex_feasibility_max_distance
  | exact _root_.max_infDist_to_family_eq_convex_feasibility_max_distance (S := S)
  | solve | apply _root_.max_infDist_to_family_eq_convex_feasibility_max_distance <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (S : ι → Set E) (x : E) :
    max_infDist_to_family S x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)) := by
  first
  | exact _root_.max_infDist_to_family_apply
  | exact _root_.max_infDist_to_family_apply (S := S) (x := x)
  | solve | apply _root_.max_infDist_to_family_apply <;> assumption

#print axioms recovered_2

theorem recovered_3 (S : ι → Set E) (x : E) :
    0 ≤ max_infDist_to_family S x := by
  first
  | exact _root_.max_infDist_to_family_nonneg
  | exact _root_.max_infDist_to_family_nonneg (S := S) (x := x)
  | solve | apply _root_.max_infDist_to_family_nonneg <;> assumption

#print axioms recovered_3

theorem recovered_4
    (S : ι → Set E) {x : E} (hx : x ∈ ⋂ i, S i) :
    max_infDist_to_family S x = 0 := by
  first
  | exact _root_.max_infDist_to_family_eq_zero_of_mem_iInter
  | exact _root_.max_infDist_to_family_eq_zero_of_mem_iInter (S := S) (x := x) (hx := hx)
  | solve | apply _root_.max_infDist_to_family_eq_zero_of_mem_iInter <;> assumption

#print axioms recovered_4

theorem recovered_5
    (S : ι → Set E) (hclosed : ∀ i, IsClosed (S i))
    (hnonempty : (⋂ i, S i).Nonempty) :
    {x | IsMinOn (max_infDist_to_family S) Set.univ x} = ⋂ i, S i := by
  first
  | exact _root_.global_minimizers_max_infDist_to_family
  | exact _root_.global_minimizers_max_infDist_to_family (S := S) (hclosed := hclosed) (hnonempty := hnonempty)
  | solve | apply _root_.global_minimizers_max_infDist_to_family <;> assumption

#print axioms recovered_5

theorem recovered_6
    (S : ι → Set E) (hnonempty : (⋂ i, S i).Nonempty) :
    sInf (Set.range (max_infDist_to_family S)) = 0 := by
  first
  | exact _root_.sInf_range_max_infDist_to_family_eq_zero
  | exact _root_.sInf_range_max_infDist_to_family_eq_zero (S := S) (hnonempty := hnonempty)
  | solve | apply _root_.sInf_range_max_infDist_to_family_eq_zero <;> assumption

#print axioms recovered_6

theorem recovered_7 (S : ι → Set E) :
    LipschitzWith 1 (max_infDist_to_family S) := by
  first
  | exact _root_.lipschitzWith_max_infDist_to_family
  | exact _root_.lipschitzWith_max_infDist_to_family (S := S)
  | solve | apply _root_.lipschitzWith_max_infDist_to_family <;> assumption

#print axioms recovered_7
end



end Recovery_F_092690d3656508f3e16db4e2
