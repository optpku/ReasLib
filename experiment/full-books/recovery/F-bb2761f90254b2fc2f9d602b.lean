import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bb2761f90254b2fc2f9d602b




-- Declarations for this item will be appended below by the statement pipeline.

open Set

universe u

section

variable {X : Type u}

/-  The source-facing real epigraph of an extended-real-valued function. -/

def recovered_0 (f : X → EReal) : Set (X × ℝ) :=
  {p | f p.1 ≤ (p.2 : EReal)}


example : @recovered_0 = @_root_.realEpigraph := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : X → EReal} {x : X} {y : ℝ} :
    (x, y) ∈ realEpigraph f ↔ f x ≤ (y : EReal) := by
  first
  | exact _root_.mem_realEpigraph
  | solve | apply _root_.mem_realEpigraph <;> assumption

#print axioms recovered_1

theorem recovered_2 (f : X → EReal) :
    realEpigraph f =
      (fun p : X × ℝ ↦ (p.1, (p.2 : EReal))) ⁻¹' {p : X × EReal | f p.1 ≤ p.2} := by
  first
  | exact _root_.realEpigraph_eq_preimage_epigraph
  | solve | apply _root_.realEpigraph_eq_preimage_epigraph <;> assumption

#print axioms recovered_2
end

section

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-  Helper for Theorem 2.2: the `⊥`-sublevel set is the intersection of all real sublevel sets. -/

lemma recovered_3 (f : X → EReal) :
    f ⁻¹' Iic (⊥ : EReal) = ⋂ a : ℝ, f ⁻¹' Iic (a : EReal) := by
  first
  | exact _root_.preimage_Iic_bot_eq_iInter_realSublevelSets
  | solve | apply _root_.preimage_Iic_bot_eq_iInter_realSublevelSets <;> assumption

#print axioms recovered_3

lemma recovered_4 {f : X → EReal}
    (h : ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))) :
    ∀ b : EReal, IsClosed (f ⁻¹' Iic b) := by
  first
  | exact _root_.isClosed_erealSublevelSet_of_isClosed_realSublevelSets
  | solve | apply _root_.isClosed_erealSublevelSet_of_isClosed_realSublevelSets <;> assumption

#print axioms recovered_4

lemma recovered_5 {f : X → EReal}
    (hEpi : IsClosed (realEpigraph f)) (a : ℝ) :
    IsClosed (f ⁻¹' Iic (a : EReal)) := by
  first
  | exact _root_.isClosed_realSublevelSet_of_isClosed_realEpigraph
  | solve | apply _root_.isClosed_realSublevelSet_of_isClosed_realEpigraph <;> assumption

#print axioms recovered_5

theorem recovered_6 (f : X → EReal) :
    LowerSemicontinuous f ↔ IsClosed (realEpigraph f) := by
  first
  | exact _root_.lowerSemicontinuous_iff_isClosed_real_epigraph
  | solve | apply _root_.lowerSemicontinuous_iff_isClosed_real_epigraph <;> assumption

#print axioms recovered_6

theorem recovered_7 (f : X → EReal) :
    LowerSemicontinuous f ↔ ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal)) := by
  first
  | exact _root_.lowerSemicontinuous_iff_isClosed_real_sublevelSets
  | solve | apply _root_.lowerSemicontinuous_iff_isClosed_real_sublevelSets <;> assumption

#print axioms recovered_7

theorem LowerSemicontinuous.recovered_8 {f : X → EReal}
    (hf : LowerSemicontinuous f) (a : ℝ) :
    IsClosed (f ⁻¹' Iic (a : EReal)) := by
  first
  | exact _root_.LowerSemicontinuous.isClosed_real_sublevelSet
  | solve | apply _root_.LowerSemicontinuous.isClosed_real_sublevelSet <;> assumption

#print axioms LowerSemicontinuous.recovered_8

theorem recovered_9 (f : X → EReal) :
    List.TFAE
      [LowerSemicontinuous f,
        IsClosed (realEpigraph f),
        ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))] := by
  first
  | exact _root_.ereal_lowerSemicontinuous_tfae
  | solve | apply _root_.ereal_lowerSemicontinuous_tfae <;> assumption

#print axioms recovered_9
end



end Recovery_F_bb2761f90254b2fc2f9d602b
