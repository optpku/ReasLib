import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_20
import ReasLib.Analysis.MetricSpace.DistanceToSets
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_76c1cfca49686d9db39f3adf



                                                                               

universe u v

section

open Metric

variable {α : Type u} [PseudoMetricSpace α]
variable {ι : Type v} [Finite ι] [Nonempty ι]

                                                                                       
                                                                                            
                                                                                           

                                                                                            

noncomputable def recovered_0 (S : ι → Set α) : α → ℝ :=
  fun x ↦ ⨆ i, Metric.infDist x (S i)

                                                                                                 
                                        

example : @recovered_0 = (by first | exact @_root_.max_distance_to_sets | (apply _root_.max_distance_to_sets <;> assumption) | (intros; apply _root_.max_distance_to_sets <;> assumption)) := rfl
#print axioms recovered_0
omit [Finite ι] [Nonempty ι] in
                                                                                         
                              

theorem recovered_1 (S : ι → Set α) (x : α) :
    max_distance_to_sets S x = ⨆ i, Metric.infDist x (S i) := by
  first
  | exact _root_.max_distance_to_sets_eq_iSup
  | exact _root_.max_distance_to_sets_eq_iSup (S := S) (x := x)
  | solve | apply _root_.max_distance_to_sets_eq_iSup <;> assumption
  | solve | symm; apply _root_.max_distance_to_sets_eq_iSup <;> assumption

#print axioms recovered_1
omit [Finite ι] in
                                                                                 
                                                                   

lemma recovered_2 (S : ι → Set α) [Fintype ι] (x : α) :
    max_distance_to_sets S x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)) := by
  first
  | exact _root_.max_distance_to_sets_eq_sup'_univ
  | exact _root_.max_distance_to_sets_eq_sup'_univ (S := S) (x := x)
  | solve | apply _root_.max_distance_to_sets_eq_sup'_univ <;> assumption
  | solve | symm; apply _root_.max_distance_to_sets_eq_sup'_univ <;> assumption

#print axioms recovered_2

lemma recovered_3 (S : ι → Set α) (x y : α) :
    max_distance_to_sets S x ≤ max_distance_to_sets S y + dist x y := by
  first
  | exact _root_.max_distance_to_sets_le_add_dist
  | exact _root_.max_distance_to_sets_le_add_dist (S := S) (x := x) (y := y)
  | solve | apply _root_.max_distance_to_sets_le_add_dist <;> assumption
  | solve | symm; apply _root_.max_distance_to_sets_le_add_dist <;> assumption

#print axioms recovered_3

theorem recovered_4 (S : ι → Set α) :
    LipschitzWith 1 (max_distance_to_sets S) := by
  first
  | exact _root_.lipschitzWith_max_distance_to_sets
  | exact _root_.lipschitzWith_max_distance_to_sets (S := S)
  | solve | apply _root_.lipschitzWith_max_distance_to_sets <;> assumption
  | solve | symm; apply _root_.lipschitzWith_max_distance_to_sets <;> assumption

#print axioms recovered_4
end



end Recovery_F_76c1cfca49686d9db39f3adf
