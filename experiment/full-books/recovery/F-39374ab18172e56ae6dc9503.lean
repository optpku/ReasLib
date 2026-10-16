import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section05_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_39374ab18172e56ae6dc9503




section Chap07
section Section05

/-  Helper for Lemma 7.12: the image under `Subtype.val` of a continuous preimage
of an open set in the subtype codomain is open in the ambient space. -/

lemma recovered_0
    {m p : ℕ} {W : Set (EuclideanSpace ℝ (Fin m))} (hW : IsOpen W)
    {g : W → EuclideanSpace ℝ (Fin p)} (hg : Continuous g)
    {V : Set (EuclideanSpace ℝ (Fin p))} (hV : IsOpen V) :
    IsOpen (Subtype.val '' (g ⁻¹' V)) := by
  first
  | exact _root_.helperForLemma_7_12_isOpen_image_preimage_subtypeVal
  | solve | apply _root_.helperForLemma_7_12_isOpen_image_preimage_subtypeVal <;> assumption

#print axioms recovered_0

lemma recovered_1
    {n m p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (EuclideanSpace ℝ (Fin m))} {f : Ω → W}
    {g : W → EuclideanSpace ℝ (Fin p)}
    (V : Set (EuclideanSpace ℝ (Fin p))) :
    (fun x : Ω => g (f x)) ⁻¹' V =
      (fun x : Ω => ((f x : EuclideanSpace ℝ (Fin m)))) ⁻¹'
        (Subtype.val '' (g ⁻¹' V)) := by
  first
  | exact _root_.helperForLemma_7_12_comp_preimage_eq_coe_preimage_image
  | solve | apply _root_.helperForLemma_7_12_comp_preimage_eq_coe_preimage_image <;> assumption

#print axioms recovered_1

lemma recovered_2
    {n m p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (EuclideanSpace ℝ (Fin m))} {f : Ω → W}
    {g : W → EuclideanSpace ℝ (Fin p)}
    {V : Set (EuclideanSpace ℝ (Fin p))}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hEq :
      Subtype.val '' (((fun x : Ω => ((f x : EuclideanSpace ℝ (Fin m)))) ⁻¹'
          (Subtype.val '' (g ⁻¹' V)))) = Ω ∩ E) :
    Subtype.val '' ((fun x : Ω => g (f x)) ⁻¹' V) = Ω ∩ E := by
  first
  | exact _root_.helperForLemma_7_12_image_preimage_inter_representation
  | solve | apply _root_.helperForLemma_7_12_image_preimage_inter_representation <;> assumption

#print axioms recovered_2

lemma recovered_3
    {n m p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (EuclideanSpace ℝ (Fin m))} (hW : IsOpen W)
    {f : Ω → W}
    (hf : IsLebesgueMeasurableFunction n m Ω
      (fun x => (f x : EuclideanSpace ℝ (Fin m))))
    {g : W → EuclideanSpace ℝ (Fin p)} (hg : Continuous g) :
    IsLebesgueMeasurableFunction n p Ω (fun x => g (f x)) := by
  first
  | exact _root_.isLebesgueMeasurableFunction_comp_continuous
  | solve | apply _root_.isLebesgueMeasurableFunction_comp_continuous <;> assumption

#print axioms recovered_3

lemma recovered_4
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ} (V : Set ℝ) :
    Subtype.val '' (f ⁻¹' V) ⊆ Ω := by
  first
  | exact _root_.helperForLemma_7_13_preimageImage_subset
  | solve | apply _root_.helperForLemma_7_13_preimageImage_subset <;> assumption

#print axioms recovered_4

lemma recovered_5
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ} (V : Set ℝ) :
    Subtype.val '' (f ⁻¹' Vᶜ) = Ω \ (Subtype.val '' (f ⁻¹' V)) := by
  first
  | exact _root_.helperForLemma_7_13_preimageImage_compl
  | solve | apply _root_.helperForLemma_7_13_preimageImage_compl <;> assumption

#print axioms recovered_5

lemma recovered_6
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ} (V : ℕ → Set ℝ) :
    Subtype.val '' (f ⁻¹' (⋃ i, V i)) = ⋃ i, (Subtype.val '' (f ⁻¹' V i)) := by
  first
  | exact _root_.helperForLemma_7_13_preimageImage_iUnion
  | solve | apply _root_.helperForLemma_7_13_preimageImage_iUnion <;> assumption

#print axioms recovered_6

lemma recovered_7
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hIoi : ∀ a : ℝ,
      MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' Set.Ioi a))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ V : Set ℝ, MeasurableSet V →
      MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' V))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForLemma_7_13_nullMeasurable_preimage_of_measurableSet
  | solve | apply _root_.helperForLemma_7_13_nullMeasurable_preimage_of_measurableSet <;> assumption

#print axioms recovered_7

theorem recovered_8
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ} :
    MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) →
      (IsLebesgueMeasurableScalarFunction n Ω f ↔
        ∀ a : ℝ,
          MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' Set.Ioi a))
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  first
  | exact _root_.isLebesgueMeasurableScalarFunction_iff_preimage_Ioi_nullMeasurable
  | solve | apply _root_.isLebesgueMeasurableScalarFunction_iff_preimage_Ioi_nullMeasurable <;> assumption

#print axioms recovered_8

def recovered_9 (n : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : Ω → EReal) : Prop :=
  MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
    ∀ a : ℝ,
      MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' Set.Ioi (a : EReal)))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))

/-  Helper for Lemma 7.14: the superlevel preimage of a pointwise `iSup` is the
union of superlevel preimages. -/

example : @recovered_9 = @_root_.IsLebesgueMeasurableExtendedRealFunction := rfl
#print axioms recovered_9

lemma recovered_10
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (u : ι → Ω → EReal) (a : ℝ) :
    Subtype.val '' ((fun x : Ω => ⨆ i : ι, u i x) ⁻¹' Set.Ioi (a : EReal)) =
      ⋃ i : ι, Subtype.val '' ((u i) ⁻¹' Set.Ioi (a : EReal)) := by
  first
  | exact _root_.helperForLemma_7_14_preimageImage_iSup_Ioi
  | solve | apply _root_.helperForLemma_7_14_preimageImage_iSup_Ioi <;> assumption

#print axioms recovered_10

lemma recovered_11
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (u : ι → Ω → EReal) (a : ℝ) :
    Subtype.val '' ((fun x : Ω => ⨅ i : ι, u i x) ⁻¹' Set.Ioi (a : EReal)) =
      ⋃ q : {q : ℚ // (a : EReal) < (((q : ℚ) : ℝ) : EReal)},
        (Ω ∩ ⋂ i : ι,
          Subtype.val '' ((u i) ⁻¹' Set.Ioi ((((q.1 : ℚ) : ℝ) : EReal)))) := by
  first
  | exact _root_.helperForLemma_7_14_preimageImage_iInf_Ioi_rat
  | solve | apply _root_.helperForLemma_7_14_preimageImage_iInf_Ioi_rat <;> assumption

#print axioms recovered_11

lemma recovered_12
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (u : ι → Ω → EReal)
    (hIoi : ∀ i : ι, ∀ a : ℝ,
      MeasureTheory.NullMeasurableSet (Subtype.val '' ((u i) ⁻¹' Set.Ioi (a : EReal)))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨆ i : ι, u i x) := by
  first
  | exact _root_.helperForLemma_7_14_isLebesgueMeasurable_iSup_of_superlevel
  | solve | apply _root_.helperForLemma_7_14_isLebesgueMeasurable_iSup_of_superlevel <;> assumption

#print axioms recovered_12

lemma recovered_13
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (u : ι → Ω → EReal)
    (hIoi : ∀ i : ι, ∀ a : ℝ,
      MeasureTheory.NullMeasurableSet (Subtype.val '' ((u i) ⁻¹' Set.Ioi (a : EReal)))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨅ i : ι, u i x) := by
  first
  | exact _root_.helperForLemma_7_14_isLebesgueMeasurable_iInf_of_superlevel
  | solve | apply _root_.helperForLemma_7_14_isLebesgueMeasurable_iInf_of_superlevel <;> assumption

#print axioms recovered_13

lemma recovered_14
    {α : Type*} [CompleteLattice α] (u : ℕ → α) :
    Filter.limsup u Filter.atTop =
      ⨅ N : ℕ, ⨆ k : {m : ℕ // N ≤ m}, u k.1 := by
  first
  | exact _root_.helperForLemma_7_14_limsup_nat_rewrite
  | solve | apply _root_.helperForLemma_7_14_limsup_nat_rewrite <;> assumption

#print axioms recovered_14

lemma recovered_15
    {α : Type*} [CompleteLattice α] (u : ℕ → α) :
    Filter.liminf u Filter.atTop =
      ⨆ N : ℕ, ⨅ k : {m : ℕ // N ≤ m}, u k.1 := by
  first
  | exact _root_.helperForLemma_7_14_liminf_nat_rewrite
  | solve | apply _root_.helperForLemma_7_14_liminf_nat_rewrite <;> assumption

#print axioms recovered_15

theorem recovered_16
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → Ω → EReal}
    (hf : ∀ k : ℕ, IsLebesgueMeasurableExtendedRealFunction n Ω (f k)) :
    IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨆ k : ℕ, f k x) ∧
      IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨅ k : ℕ, f k x) ∧
      IsLebesgueMeasurableExtendedRealFunction n Ω
        (fun x => ⨅ N : ℕ, ⨆ k : {m : ℕ // N ≤ m}, f k.1 x) ∧
      IsLebesgueMeasurableExtendedRealFunction n Ω
        (fun x => ⨆ N : ℕ, ⨅ k : {m : ℕ // N ≤ m}, f k.1 x) ∧
      ∀ g : Ω → EReal,
        (∀ x : Ω, Filter.Tendsto (fun k : ℕ => f k x) Filter.atTop (nhds (g x))) →
          IsLebesgueMeasurableExtendedRealFunction n Ω g := by
  first
  | exact _root_.isLebesgueMeasurableExtendedRealFunction_iSup_iInf_limsup_liminf
  | solve | apply _root_.isLebesgueMeasurableExtendedRealFunction_iSup_iInf_limsup_liminf <;> assumption

#print axioms recovered_16

theorem recovered_17
    {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEMeasurable f
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hfg : ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) A = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ∉ A → f x = g x) :
    AEMeasurable g
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.aemeasurable_of_eq_outside_nullSet
  | solve | apply _root_.aemeasurable_of_eq_outside_nullSet <;> assumption

#print axioms recovered_17
end Section05
end Chap07



end Recovery_F_39374ab18172e56ae6dc9503
