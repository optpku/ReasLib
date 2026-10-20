import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import Mathlib.Data.List.TFAE
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Data.EReal.Function
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bb2761f90254b2fc2f9d602b




                                                                               

open Set

universe u

section

variable {X : Type u}

                                                                           

def recovered_0 (f : X → EReal) : Set (X × ℝ) :=
  {p | f p.1 ≤ (p.2 : EReal)}


example : @recovered_0 = (by first | exact @_root_.realEpigraph | (apply _root_.realEpigraph <;> assumption) | (intros; apply _root_.realEpigraph <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : X → EReal} {x : X} {y : ℝ} :
    (x, y) ∈ realEpigraph f ↔ f x ≤ (y : EReal) := by
  first
  | exact _root_.mem_realEpigraph
  | exact _root_.mem_realEpigraph (f := f) (x := x) (y := y)
  | solve | apply _root_.mem_realEpigraph <;> assumption
  | solve | symm; apply _root_.mem_realEpigraph <;> assumption

#print axioms recovered_1

theorem recovered_2 (f : X → EReal) :
    realEpigraph f =
      (fun p : X × ℝ ↦ (p.1, (p.2 : EReal))) ⁻¹' {p : X × EReal | f p.1 ≤ p.2} := by
  first
  | exact _root_.realEpigraph_eq_preimage_epigraph
  | exact _root_.realEpigraph_eq_preimage_epigraph (f := f)
  | solve | apply _root_.realEpigraph_eq_preimage_epigraph <;> assumption
  | solve | symm; apply _root_.realEpigraph_eq_preimage_epigraph <;> assumption

#print axioms recovered_2
end

section

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
                                                                                                  

lemma recovered_3 (f : X → EReal) :
    f ⁻¹' Iic (⊥ : EReal) = ⋂ a : ℝ, f ⁻¹' Iic (a : EReal) := by
  first
  | exact _root_.preimage_Iic_bot_eq_iInter_realSublevelSets
  | exact _root_.preimage_Iic_bot_eq_iInter_realSublevelSets (f := f)
  | solve | apply _root_.preimage_Iic_bot_eq_iInter_realSublevelSets <;> assumption
  | solve | symm; apply _root_.preimage_Iic_bot_eq_iInter_realSublevelSets <;> assumption

#print axioms recovered_3

lemma recovered_4 {f : X → EReal}
    (h : ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))) :
    ∀ b : EReal, IsClosed (f ⁻¹' Iic b) := by
  first
  | exact _root_.isClosed_erealSublevelSet_of_isClosed_realSublevelSets
  | exact _root_.isClosed_erealSublevelSet_of_isClosed_realSublevelSets (f := f) (h := h)
  | solve | apply _root_.isClosed_erealSublevelSet_of_isClosed_realSublevelSets <;> assumption
  | solve | symm; apply _root_.isClosed_erealSublevelSet_of_isClosed_realSublevelSets <;> assumption

#print axioms recovered_4

lemma recovered_5 {f : X → EReal}
    (hEpi : IsClosed (realEpigraph f)) (a : ℝ) :
    IsClosed (f ⁻¹' Iic (a : EReal)) := by
  first
  | exact _root_.isClosed_realSublevelSet_of_isClosed_realEpigraph
  | exact _root_.isClosed_realSublevelSet_of_isClosed_realEpigraph (f := f) (hEpi := hEpi) (a := a)
  | solve | apply _root_.isClosed_realSublevelSet_of_isClosed_realEpigraph <;> assumption
  | solve | symm; apply _root_.isClosed_realSublevelSet_of_isClosed_realEpigraph <;> assumption

#print axioms recovered_5

theorem recovered_6 (f : X → EReal) :
    LowerSemicontinuous f ↔ IsClosed (realEpigraph f) := by
  first
  | exact _root_.lowerSemicontinuous_iff_isClosed_real_epigraph
  | exact _root_.lowerSemicontinuous_iff_isClosed_real_epigraph (f := f)
  | solve | apply _root_.lowerSemicontinuous_iff_isClosed_real_epigraph <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_iff_isClosed_real_epigraph <;> assumption

#print axioms recovered_6

theorem recovered_7 (f : X → EReal) :
    LowerSemicontinuous f ↔ ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal)) := by
  first
  | exact _root_.lowerSemicontinuous_iff_isClosed_real_sublevelSets
  | exact _root_.lowerSemicontinuous_iff_isClosed_real_sublevelSets (f := f)
  | solve | apply _root_.lowerSemicontinuous_iff_isClosed_real_sublevelSets <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_iff_isClosed_real_sublevelSets <;> assumption

#print axioms recovered_7

theorem LowerSemicontinuous.recovered_8 {f : X → EReal}
    (hf : LowerSemicontinuous f) (a : ℝ) :
    IsClosed (f ⁻¹' Iic (a : EReal)) := by
  first
  | exact _root_.LowerSemicontinuous.isClosed_real_sublevelSet
  | exact _root_.LowerSemicontinuous.isClosed_real_sublevelSet (f := f) (hf := hf) (a := a)
  | solve | apply _root_.LowerSemicontinuous.isClosed_real_sublevelSet <;> assumption
  | solve | symm; apply _root_.LowerSemicontinuous.isClosed_real_sublevelSet <;> assumption

#print axioms LowerSemicontinuous.recovered_8

theorem recovered_9 (f : X → EReal) :
    List.TFAE
      [LowerSemicontinuous f,
        IsClosed (realEpigraph f),
        ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))] := by
  first
  | exact _root_.ereal_lowerSemicontinuous_tfae
  | exact _root_.ereal_lowerSemicontinuous_tfae (f := f)
  | solve | apply _root_.ereal_lowerSemicontinuous_tfae <;> assumption
  | solve | symm; apply _root_.ereal_lowerSemicontinuous_tfae <;> assumption

#print axioms recovered_9
end



end Recovery_F_bb2761f90254b2fc2f9d602b
