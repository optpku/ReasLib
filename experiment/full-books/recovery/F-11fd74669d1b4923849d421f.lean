import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_22
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_5
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_11fd74669d1b4923849d421f










                                                                               

open scoped Interval
open scoped Gradient

section

                                                                                          
                                                                                            
                                                                                             
                                                                                                
                                                                                      

                                                                                           
                                                                                   

theorem recovered_0
    {f : ℝ → EReal} {t g : ℝ} :
    g ∈ euclideanSubdifferential f t ↔
      t ∈ effective_domain f ∧ ∀ y : ℝ, f y ≥ f t + ((g * (y - t) : ℝ) : EReal) := by
  first
  | exact _root_.real_slope_mem_euclideanSubdifferential_iff
  | exact _root_.real_slope_mem_euclideanSubdifferential_iff (f := f) (t := t) (g := g)
  | solve | apply _root_.real_slope_mem_euclideanSubdifferential_iff <;> assumption
  | solve | symm; apply _root_.real_slope_mem_euclideanSubdifferential_iff <;> assumption

#print axioms recovered_0

def recovered_1 (f : ℝ → EReal) (a b : ℝ) (h : ℝ → ℝ) : Prop :=
  IntervalIntegrable h MeasureTheory.volume a b ∧
    ∀ t ∈ Set.Ioo a b, h t ∈ euclideanSubdifferential f t


example : @recovered_1 = (by first | exact @_root_.IsSubgradientSelectionOnInterval | (apply _root_.IsSubgradientSelectionOnInterval <;> assumption) | (intros; apply _root_.IsSubgradientSelectionOnInterval <;> assumption)) := rfl
#print axioms recovered_1
namespace IsSubgradientSelectionOnInterval

                                                                                   

theorem recovered_2
    {f : ℝ → EReal} {a b : ℝ} {h : ℝ → ℝ}
    (hh : IsSubgradientSelectionOnInterval f a b h) :
    IntervalIntegrable h MeasureTheory.volume a b := by
  first
  | exact _root_.IsSubgradientSelectionOnInterval.intervalIntegrable
  | exact _root_.IsSubgradientSelectionOnInterval.intervalIntegrable (f := f) (a := a) (b := b) (h := h) (hh := hh)
  | solve | apply _root_.IsSubgradientSelectionOnInterval.intervalIntegrable <;> assumption
  | solve | symm; apply _root_.IsSubgradientSelectionOnInterval.intervalIntegrable <;> assumption

#print axioms IsSubgradientSelectionOnInterval.recovered_2

theorem recovered_3
    {f : ℝ → EReal} {a b : ℝ} {h : ℝ → ℝ}
    (hh : IsSubgradientSelectionOnInterval f a b h) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    h t ∈ euclideanSubdifferential f t := by
  first
  | exact _root_.IsSubgradientSelectionOnInterval.mem_euclideanSubdifferential
  | exact _root_.IsSubgradientSelectionOnInterval.mem_euclideanSubdifferential (f := f) (a := a) (b := b) (h := h) (hh := hh) (t := t) (ht := ht)
  | solve | apply _root_.IsSubgradientSelectionOnInterval.mem_euclideanSubdifferential <;> assumption
  | solve | symm; apply _root_.IsSubgradientSelectionOnInterval.mem_euclideanSubdifferential <;> assumption

#print axioms IsSubgradientSelectionOnInterval.recovered_3
end IsSubgradientSelectionOnInterval

                                                                                   
                                                                      

lemma recovered_4
    {f : ℝ → EReal} {a b t : ℝ} (hdom : Set.Icc a b ⊆ effective_domain f)
    (ht : t ∈ Set.Ioo a b) :
    t ∈ interior (effective_domain f) := by
  first
  | exact _root_.mem_interior_effectiveDomain_of_mem_Ioo
  | exact _root_.mem_interior_effectiveDomain_of_mem_Ioo (f := f) (a := a) (b := b) (t := t) (hdom := hdom) (ht := ht)
  | solve | apply _root_.mem_interior_effectiveDomain_of_mem_Ioo <;> assumption
  | solve | symm; apply _root_.mem_interior_effectiveDomain_of_mem_Ioo <;> assumption

#print axioms recovered_4

lemma recovered_5
    (f : ℝ → EReal) (h_convex : is_convex_function f) {a b t : ℝ}
    (hdom : Set.Icc a b ⊆ effective_domain f) (ht : t ∈ Set.Ioo a b) :
    Set.Nonempty (euclideanSubdifferential f t) := by
  first
  | exact _root_.euclideanSubdifferential_nonempty_of_mem_Ioo
  | exact _root_.euclideanSubdifferential_nonempty_of_mem_Ioo (f := f) (h_convex := h_convex) (a := a) (b := b) (t := t) (hdom := hdom) (ht := ht)
  | solve | apply _root_.euclideanSubdifferential_nonempty_of_mem_Ioo <;> assumption
  | solve | symm; apply _root_.euclideanSubdifferential_nonempty_of_mem_Ioo <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_convex : is_convex_function f)
    {a b : ℝ} (hab : a < b) (hdom : Set.Icc a b ⊆ effective_domain f)
    (hac : AbsolutelyContinuousOnInterval (fun x ↦ (f x).toReal) a b) :
    ∃ h : ℝ → ℝ,
      IsSubgradientSelectionOnInterval f a b h ∧
        (f b).toReal - (f a).toReal = ∫ t in a..b, h t := by
  first
  | exact _root_.exists_subgradient_selection_of_absolutelyContinuousToReal
  | exact _root_.exists_subgradient_selection_of_absolutelyContinuousToReal (f := f) (hne_bot := hne_bot) (h_convex := h_convex) (a := a) (b := b) (hab := hab) (hdom := hdom) (hac := hac)
  | solve | apply _root_.exists_subgradient_selection_of_absolutelyContinuousToReal <;> assumption
  | solve | symm; apply _root_.exists_subgradient_selection_of_absolutelyContinuousToReal <;> assumption

#print axioms recovered_6

lemma recovered_7
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_convex : is_convex_function f)
    {a b t : ℝ} (hdom : Set.Icc a b ⊆ effective_domain f) (ht : t ∈ Set.Ioo a b) :
    derivWithin (fun x ↦ (f x).toReal) (Set.Ioi t) t ∈ euclideanSubdifferential f t := by
  first
  | exact _root_.rightDeriv_mem_euclideanSubdifferentialOnIoo
  | exact _root_.rightDeriv_mem_euclideanSubdifferentialOnIoo (f := f) (hne_bot := hne_bot) (h_convex := h_convex) (a := a) (b := b) (t := t) (hdom := hdom) (ht := ht)
  | solve | apply _root_.rightDeriv_mem_euclideanSubdifferentialOnIoo <;> assumption
  | solve | symm; apply _root_.rightDeriv_mem_euclideanSubdifferentialOnIoo <;> assumption

#print axioms recovered_7

theorem recovered_8
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) {a b : ℝ} (hab : a < b)
    (hdom : Set.Icc a b ⊆ effective_domain f)
    (hint :
      IntervalIntegrable (fun x ↦ derivWithin (fun y ↦ (f y).toReal) (Set.Ioi x) x)
        MeasureTheory.volume a b) :
    ∃ h : ℝ → ℝ,
      IsSubgradientSelectionOnInterval f a b h ∧
        (f b).toReal - (f a).toReal = ∫ t in a..b, h t := by
  first
  | exact _root_.exists_subgradient_selection_of_rightDerivIntervalIntegrable
  | exact _root_.exists_subgradient_selection_of_rightDerivIntervalIntegrable (f := f) (hne_bot := hne_bot) (h_closed := h_closed) (h_convex := h_convex) (a := a) (b := b) (hab := hab) (hdom := hdom) (hint := hint)
  | solve | apply _root_.exists_subgradient_selection_of_rightDerivIntervalIntegrable <;> assumption
  | solve | symm; apply _root_.exists_subgradient_selection_of_rightDerivIntervalIntegrable <;> assumption

#print axioms recovered_8

lemma recovered_9
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) {a b : ℝ} (hab : a < b)
    (hdom : Set.Icc a b ⊆ effective_domain f) :
    IntervalIntegrable
      (fun x ↦ derivWithin (fun y ↦ (f y).toReal) (Set.Ioi x) x)
      MeasureTheory.volume a ((a + b) / 2) := by
  first
  | exact _root_.rightDeriv_intervalIntegrableOnLeftHalf
  | exact _root_.rightDeriv_intervalIntegrableOnLeftHalf (f := f) (hne_bot := hne_bot) (h_closed := h_closed) (h_convex := h_convex) (a := a) (b := b) (hab := hab) (hdom := hdom)
  | solve | apply _root_.rightDeriv_intervalIntegrableOnLeftHalf <;> assumption
  | solve | symm; apply _root_.rightDeriv_intervalIntegrableOnLeftHalf <;> assumption

#print axioms recovered_9

lemma recovered_10
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) {a b : ℝ} (hab : a < b)
    (hdom : Set.Icc a b ⊆ effective_domain f) :
    IntervalIntegrable
      (fun x ↦ derivWithin (fun y ↦ (f y).toReal) (Set.Ioi x) x)
      MeasureTheory.volume ((a + b) / 2) b := by
  first
  | exact _root_.rightDeriv_intervalIntegrableOnRightHalf
  | exact _root_.rightDeriv_intervalIntegrableOnRightHalf (f := f) (hne_bot := hne_bot) (h_closed := h_closed) (h_convex := h_convex) (a := a) (b := b) (hab := hab) (hdom := hdom)
  | solve | apply _root_.rightDeriv_intervalIntegrableOnRightHalf <;> assumption
  | solve | symm; apply _root_.rightDeriv_intervalIntegrableOnRightHalf <;> assumption

#print axioms recovered_10

lemma recovered_11
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) {a b : ℝ} (hab : a < b)
    (hdom : Set.Icc a b ⊆ effective_domain f) :
    IntervalIntegrable
      (fun x ↦ derivWithin (fun y ↦ (f y).toReal) (Set.Ioi x) x)
      MeasureTheory.volume a b := by
  first
  | exact _root_.rightDeriv_intervalIntegrableOnIccOfLowerSemicontinuousConvex
  | exact _root_.rightDeriv_intervalIntegrableOnIccOfLowerSemicontinuousConvex (f := f) (hne_bot := hne_bot) (h_closed := h_closed) (h_convex := h_convex) (a := a) (b := b) (hab := hab) (hdom := hdom)
  | solve | apply _root_.rightDeriv_intervalIntegrableOnIccOfLowerSemicontinuousConvex <;> assumption
  | solve | symm; apply _root_.rightDeriv_intervalIntegrableOnIccOfLowerSemicontinuousConvex <;> assumption

#print axioms recovered_11

theorem recovered_12
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) {a b : ℝ} (hab : a < b)
    (hdom : Set.Icc a b ⊆ effective_domain f) :
    ∃ h : ℝ → ℝ,
      IsSubgradientSelectionOnInterval f a b h ∧
        (f b).toReal - (f a).toReal = ∫ t in a..b, h t := by
  first
  | exact _root_.exists_subgradient_selection_eq_intervalIntegral
  | exact _root_.exists_subgradient_selection_eq_intervalIntegral (f := f) (hne_bot := hne_bot) (h_closed := h_closed) (h_convex := h_convex) (a := a) (b := b) (hab := hab) (hdom := hdom)
  | solve | apply _root_.exists_subgradient_selection_eq_intervalIntegral <;> assumption
  | solve | symm; apply _root_.exists_subgradient_selection_eq_intervalIntegral <;> assumption

#print axioms recovered_12
end



end Recovery_F_11fd74669d1b4923849d421f
