import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section01_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4b503581391a3f7250cd2f90



section Chap08
section Section01

/-  Definition 8.1 (Simple functions): for a function `f : Ω → ℝ` on a measurable-domain
subset `Ω ⊆ ℝ^n`, being simple means `Ω` is measurable, `f` is measurable, and `f` takes
only finitely many values (equivalently, `f(Ω)` is finite). -/

def recovered_0 {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : Ω → ℝ) : Prop :=
  MeasurableSet Ω ∧ Measurable f ∧ (Set.range f).Finite

/-  Helper for Lemma 8.1: the range of a pointwise sum is contained in the image of the
sum-map on the product of ranges. -/

example : @recovered_0 = @_root_.IsSimpleFunction := rfl
#print axioms recovered_0

lemma recovered_1 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : Ω → ℝ) :
    Set.range (fun x : Ω => f x + g x) ⊆
      (fun p : ℝ × ℝ => p.1 + p.2) '' ((Set.range f) ×ˢ (Set.range g)) := by
  first
  | exact _root_.helperForLemma_8_1_range_add_subset_image_prod
  | solve | apply _root_.helperForLemma_8_1_range_add_subset_image_prod <;> assumption

#print axioms recovered_1

lemma recovered_2 {n : ℕ} {Ω : Set (Fin n → ℝ)} (f g : Ω → ℝ)
    (hf : (Set.range f).Finite) (hg : (Set.range g).Finite) :
    (Set.range (fun x : Ω => f x + g x)).Finite := by
  first
  | exact _root_.helperForLemma_8_1_range_add_finite
  | solve | apply _root_.helperForLemma_8_1_range_add_finite <;> assumption

#print axioms recovered_2

lemma recovered_3 {n : ℕ} {Ω : Set (Fin n → ℝ)} (f : Ω → ℝ)
    (c : ℝ) (hf : (Set.range f).Finite) : (Set.range (fun x : Ω => c * f x)).Finite := by
  first
  | exact _root_.helperForLemma_8_1_range_constMul_finite
  | solve | apply _root_.helperForLemma_8_1_range_constMul_finite <;> assumption

#print axioms recovered_3
namespace IsSimpleFunction

/-  Helper for Lemma 8.1: simple functions are closed under pointwise addition. -/

lemma recovered_4 {n : ℕ} {Ω : Set (Fin n → ℝ)} {f g : Ω → ℝ}
    (hf : IsSimpleFunction Ω f) (hg : IsSimpleFunction Ω g) :
    IsSimpleFunction Ω (fun x : Ω => f x + g x) := by
  first
  | exact _root_.IsSimpleFunction.add
  | solve | apply _root_.IsSimpleFunction.add <;> assumption

#print axioms IsSimpleFunction.recovered_4

lemma recovered_5 {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : Ω → ℝ}
    (hf : IsSimpleFunction Ω f) (c : ℝ) :
    IsSimpleFunction Ω (fun x : Ω => c * f x) := by
  first
  | exact _root_.IsSimpleFunction.const_mul
  | solve | apply _root_.IsSimpleFunction.const_mul <;> assumption

#print axioms IsSimpleFunction.recovered_5
end IsSimpleFunction

/-  Lemma 8.1: simple functions are closed under pointwise addition and scalar multiplication. -/

theorem recovered_6 {n : ℕ} {Ω : Set (Fin n → ℝ)} {f g : Ω → ℝ}
    (hf : IsSimpleFunction Ω f) (hg : IsSimpleFunction Ω g) :
    IsSimpleFunction Ω (fun x : Ω => f x + g x) ∧
      ∀ c : ℝ, IsSimpleFunction Ω (fun x : Ω => c * f x) := by
  first
  | exact _root_.lemma_8_1
  | solve | apply _root_.lemma_8_1 <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 {n : ℕ} (Ω : Set (Fin n → ℝ)) (E : Set Ω) : Ω → ℝ :=
  letI : DecidablePred (fun y : Ω => y ∈ E) := Classical.decPred (fun y : Ω => y ∈ E)
  fun x => if x ∈ E then 1 else 0

/-  Helper for Lemma 8.2: indexing coefficients by an equivalence with `Fin N`
is injective after coercing from `Set.range f` to `ℝ`. -/

example : @recovered_7 = @_root_.characteristicFunction := rfl
#print axioms recovered_7

lemma recovered_8 {n N : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : Ω → ℝ} (e : Fin N ≃ Set.range f) :
    Function.Injective (fun i : Fin N => (e i).1) := by
  first
  | exact _root_.helperForLemma_8_2_coeffIndexing_injective
  | solve | apply _root_.helperForLemma_8_2_coeffIndexing_injective <;> assumption

#print axioms recovered_8

lemma recovered_9 {n N : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : Ω → ℝ} (hΩ : MeasurableSet Ω) (hf_meas : Measurable f) (c : Fin N → ℝ) :
    (∀ i : Fin N, MeasurableSet (((↑) : Ω → Fin n → ℝ) '' (f ⁻¹' {c i}))) ∧
      (∀ i : Fin N, (((↑) : Ω → Fin n → ℝ) '' (f ⁻¹' {c i})) ⊆ Ω) := by
  first
  | exact _root_.helperForLemma_8_2_fiberSets_measurable_subset
  | solve | apply _root_.helperForLemma_8_2_fiberSets_measurable_subset <;> assumption

#print axioms recovered_9

lemma recovered_10 {n N : ℕ} {Ω : Set (Fin n → ℝ)} {f : Ω → ℝ}
    (c : Fin N → ℝ) {x : Fin n → ℝ} (hx : x ∈ Ω) (i : Fin N) :
    x ∈ (((↑) : Ω → Fin n → ℝ) '' (f ⁻¹' {c i})) ↔ f ⟨x, hx⟩ = c i := by
  first
  | exact _root_.helperForLemma_8_2_mem_fiberSet_iff
  | solve | apply _root_.helperForLemma_8_2_mem_fiberSet_iff <;> assumption

#print axioms recovered_10

lemma recovered_11 {n N : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : Ω → ℝ} (c : Fin N → ℝ) (hc_inj : Function.Injective c) :
    Pairwise
      (fun i j : Fin N =>
        Disjoint (((↑) : Ω → Fin n → ℝ) '' (f ⁻¹' {c i}))
          (((↑) : Ω → Fin n → ℝ) '' (f ⁻¹' {c j}))) := by
  first
  | exact _root_.helperForLemma_8_2_pairwiseDisjoint_fiberSets
  | solve | apply _root_.helperForLemma_8_2_pairwiseDisjoint_fiberSets <;> assumption

#print axioms recovered_11

lemma recovered_12 {n N : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : Ω → ℝ} (e : Fin N ≃ Set.range f) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    f ⟨x, hx⟩ =
      (Finset.univ : Finset (Fin N)).sum
        (fun i : Fin N =>
          (e i).1 *
            Set.indicator (((↑) : Ω → Fin n → ℝ) '' (f ⁻¹' {(e i).1}))
              (fun _ : Fin n → ℝ => (1 : ℝ)) x) := by
  first
  | exact _root_.helperForLemma_8_2_pointwise_sum_representation
  | solve | apply _root_.helperForLemma_8_2_pointwise_sum_representation <;> assumption

#print axioms recovered_12

theorem recovered_13 {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : Ω → ℝ}
    (hΩ : MeasurableSet Ω) (hf : IsSimpleFunction Ω f) :
    ∃ N : ℕ, ∃ c : Fin N → ℝ, ∃ E : Fin N → Set (Fin n → ℝ),
      (∀ i : Fin N, MeasurableSet (E i)) ∧
      (∀ i : Fin N, E i ⊆ Ω) ∧
      Pairwise (fun i j : Fin N => Disjoint (E i) (E j)) ∧
      ∀ x : Fin n → ℝ, ∀ hx : x ∈ Ω,
        f ⟨x, hx⟩ =
          (Finset.univ : Finset (Fin N)).sum
            (fun i : Fin N =>
              c i * Set.indicator (E i) (fun _ : Fin n → ℝ => (1 : ℝ)) x) := by
  first
  | exact _root_.lemma_8_2
  | solve | apply _root_.lemma_8_2 <;> assumption

#print axioms recovered_13

def recovered_14 {n : ℕ} (Ω : Set (Fin n → ℝ)) : Type _ :=
  { f : Ω → ℝ // IsSimpleFunction Ω f ∧ ∀ x : Ω, 0 ≤ f x }

/-  Definition 8.3 (Lebesgue integral of a non-negative simple function): for
`f : Ω → [0, ∞)` simple, define
`∫_Ω f dm = ∑_{λ ∈ f(Ω), λ > 0} λ * m({x ∈ Ω | f x = λ})`. -/

example : @recovered_14 = @_root_.NonnegSimpleFunction := rfl
#print axioms recovered_14

noncomputable def recovered_15 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : NonnegSimpleFunction Ω) : ENNReal :=
  (((f.2.1.2.2.toFinset).filter (fun r : ℝ => 0 < r)).sum (fun r : ℝ =>
    ENNReal.ofReal r * MeasureTheory.volume (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r}))))

/-  Helper for Proposition 8.1.1: the integral sum is zero exactly when each positive-value
fiber has zero ambient volume. -/

example : @recovered_15 = @_root_.lebesgueIntegralNonnegSimple := rfl
#print axioms recovered_15

lemma recovered_16 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (f : NonnegSimpleFunction Ω) :
    (((f.2.1.2.2.toFinset).filter (fun r : ℝ => 0 < r)).sum (fun r : ℝ =>
      ENNReal.ofReal r * MeasureTheory.volume (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r}))) = 0) ↔
      ∀ r ∈ ((f.2.1.2.2.toFinset).filter (fun r : ℝ => 0 < r)),
        MeasureTheory.volume (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r})) = 0 := by
  first
  | exact _root_.helperForProposition_8_1_1_integral_eq_zero_iff_forall_posFiber_zero
  | solve | apply _root_.helperForProposition_8_1_1_integral_eq_zero_iff_forall_posFiber_zero <;> assumption

#print axioms recovered_16

lemma recovered_17 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (f : NonnegSimpleFunction Ω) {r : ℝ}
    (hr : r ∈ ((f.2.1.2.2.toFinset).filter (fun t : ℝ => 0 < t))) :
    (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r})) ⊆
      (((↑) : Ω → Fin n → ℝ) '' {x : Ω | f.1 x ≠ 0}) := by
  first
  | exact _root_.helperForProposition_8_1_1_posFiber_subset_nonzeroImage
  | solve | apply _root_.helperForProposition_8_1_1_posFiber_subset_nonzeroImage <;> assumption

#print axioms recovered_17

lemma recovered_18 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (f : NonnegSimpleFunction Ω) :
    (((↑) : Ω → Fin n → ℝ) '' {x : Ω | f.1 x ≠ 0}) ⊆
      (⋃ r ∈ ((f.2.1.2.2.toFinset).filter (fun t : ℝ => 0 < t)),
        (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r}))) := by
  first
  | exact _root_.helperForProposition_8_1_1_nonzeroImage_subset_iUnion_posFibers
  | solve | apply _root_.helperForProposition_8_1_1_nonzeroImage_subset_iUnion_posFibers <;> assumption

#print axioms recovered_18

lemma recovered_19 {n : ℕ}
    (S : Finset ℝ) (F : ℝ → Set (Fin n → ℝ))
    (hvol : ∀ r ∈ S, MeasureTheory.volume (F r) = 0) :
    MeasureTheory.volume (⋃ r ∈ S, F r) = 0 := by
  first
  | exact _root_.helperForProposition_8_1_1_union_volume_zero_of_fibers_zero
  | solve | apply _root_.helperForProposition_8_1_1_union_volume_zero_of_fibers_zero <;> assumption

#print axioms recovered_19

theorem recovered_20 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (f : NonnegSimpleFunction Ω) :
    (0 : ENNReal) ≤ lebesgueIntegralNonnegSimple f ∧
      lebesgueIntegralNonnegSimple f ≤ ⊤ ∧
      (lebesgueIntegralNonnegSimple f = 0 ↔
        MeasureTheory.volume (((↑) : Ω → Fin n → ℝ) '' {x : Ω | f.1 x ≠ 0}) = 0) := by
  first
  | exact _root_.lebesgueIntegralNonnegSimple_nonneg_le_top_and_eq_zero_iff
  | solve | apply _root_.lebesgueIntegralNonnegSimple_nonneg_le_top_and_eq_zero_iff <;> assumption

#print axioms recovered_20

lemma recovered_21 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : MeasurableSet Ω) {f : Ω → ENNReal} (k : ℕ) :
    IsSimpleFunction Ω (fun x : Ω => (MeasureTheory.SimpleFunc.eapprox f k x).toReal) := by
  first
  | exact _root_.helperForLemma_8_3_isSimple_toReal_eapprox
  | solve | apply _root_.helperForLemma_8_3_isSimple_toReal_eapprox <;> assumption

#print axioms recovered_21

lemma recovered_22 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : Ω → ENNReal} (k : ℕ) (x : Ω) :
    0 ≤ (MeasureTheory.SimpleFunc.eapprox f k x).toReal ∧
      (MeasureTheory.SimpleFunc.eapprox f k x).toReal ≤
        (MeasureTheory.SimpleFunc.eapprox f (k + 1) x).toReal := by
  first
  | exact _root_.helperForLemma_8_3_nonneg_mono_toReal_eapprox
  | solve | apply _root_.helperForLemma_8_3_nonneg_mono_toReal_eapprox <;> assumption

#print axioms recovered_22

lemma recovered_23 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : Ω → ENNReal} (x : Ω) (k : ℕ) :
    ENNReal.ofReal ((MeasureTheory.SimpleFunc.eapprox f k x).toReal) =
      MeasureTheory.SimpleFunc.eapprox f k x := by
  first
  | exact _root_.helperForLemma_8_3_ofReal_toReal_eapprox
  | solve | apply _root_.helperForLemma_8_3_ofReal_toReal_eapprox <;> assumption

#print axioms recovered_23

lemma recovered_24 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : Ω → ENNReal} (hf : Measurable f) (x : Ω) :
    Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal ((MeasureTheory.SimpleFunc.eapprox f k x).toReal))
      Filter.atTop (nhds (f x)) := by
  first
  | exact _root_.helperForLemma_8_3_tendsto_ofReal_toReal_eapprox
  | solve | apply _root_.helperForLemma_8_3_tendsto_ofReal_toReal_eapprox <;> assumption

#print axioms recovered_24

theorem recovered_25 {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    {f : Ω → ENNReal} (hf : Measurable f) :
    ∃ fSeq : ℕ → Ω → ℝ,
      (∀ n : ℕ, IsSimpleFunction Ω (fSeq n)) ∧
      (∀ n : ℕ, ∀ x : Ω, 0 ≤ fSeq n x ∧ fSeq n x ≤ fSeq (n + 1) x) ∧
      ∀ x : Ω, Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (fSeq n x)) Filter.atTop (nhds (f x)) := by
  first
  | exact _root_.lemma_8_3
  | solve | apply _root_.lemma_8_3 <;> assumption

#print axioms recovered_25

lemma recovered_26 {n N : ℕ}
    {E : Fin N → Set (Fin n → ℝ)} (c : Fin N → ℝ) {x : Fin n → ℝ}
    (hx : ∀ i : Fin N, x ∉ E i) :
    (Finset.univ : Finset (Fin N)).sum
      (fun i : Fin N => c i * Set.indicator (E i) (fun _ : Fin n → ℝ => (1 : ℝ)) x) = 0 := by
  first
  | exact _root_.helperForLemma_8_4_sum_indicator_eq_zero_of_not_mem
  | solve | apply _root_.helperForLemma_8_4_sum_indicator_eq_zero_of_not_mem <;> assumption

#print axioms recovered_26

lemma recovered_27 {n N : ℕ}
    {E : Fin N → Set (Fin n → ℝ)}
    (hE_disjoint : Pairwise (fun i j : Fin N => Disjoint (E i) (E j)))
    (c : Fin N → ℝ) {x : Fin n → ℝ} {i : Fin N} (hxi : x ∈ E i) :
    (Finset.univ : Finset (Fin N)).sum
      (fun j : Fin N => c j * Set.indicator (E j) (fun _ : Fin n → ℝ => (1 : ℝ)) x) = c i := by
  first
  | exact _root_.helperForLemma_8_4_sum_indicator_eq_coeff_of_mem
  | solve | apply _root_.helperForLemma_8_4_sum_indicator_eq_coeff_of_mem <;> assumption

#print axioms recovered_27

lemma recovered_28 {n N : ℕ}
    {Ω : Set (Fin n → ℝ)} {E : Fin N → Set (Fin n → ℝ)}
    (hE_disjoint : Pairwise (fun i j : Fin N => Disjoint (E i) (E j)))
    (c : Fin N → ℝ) (f : NonnegSimpleFunction Ω)
    (hf_repr : ∀ x : Fin n → ℝ, ∀ hx : x ∈ Ω,
      f.1 ⟨x, hx⟩ =
        (Finset.univ : Finset (Fin N)).sum
          (fun i : Fin N =>
            c i * Set.indicator (E i) (fun _ : Fin n → ℝ => (1 : ℝ)) x))
    {r : ℝ} (hr_pos : 0 < r) {x : Fin n → ℝ} (hxΩ : x ∈ Ω) :
    x ∈ (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r})) ↔
      ∃ i : Fin N, x ∈ E i ∧ c i = r := by
  first
  | exact _root_.helperForLemma_8_4_value_pos_fiber_iff_exists_index
  | solve | apply _root_.helperForLemma_8_4_value_pos_fiber_iff_exists_index <;> assumption

#print axioms recovered_28

lemma recovered_29 {n N : ℕ}
    {Ω : Set (Fin n → ℝ)} {E : Fin N → Set (Fin n → ℝ)}
    (hE_meas : ∀ i : Fin N, MeasurableSet (E i))
    (hE_subset : ∀ i : Fin N, E i ⊆ Ω)
    (hE_disjoint : Pairwise (fun i j : Fin N => Disjoint (E i) (E j)))
    (c : Fin N → ℝ) (f : NonnegSimpleFunction Ω)
    (hf_repr : ∀ x : Fin n → ℝ, ∀ hx : x ∈ Ω,
      f.1 ⟨x, hx⟩ =
        (Finset.univ : Finset (Fin N)).sum
          (fun i : Fin N =>
            c i * Set.indicator (E i) (fun _ : Fin n → ℝ => (1 : ℝ)) x))
    {r : ℝ} (hr_pos : 0 < r) :
    MeasureTheory.volume (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r})) =
      (Finset.univ.filter (fun i : Fin N => c i = r)).sum
        (fun i : Fin N => MeasureTheory.volume (E i)) := by
  first
  | exact _root_.helperForLemma_8_4_measure_pos_fiber_as_filtered_sum
  | solve | apply _root_.helperForLemma_8_4_measure_pos_fiber_as_filtered_sum <;> assumption

#print axioms recovered_29

lemma recovered_30 {n N : ℕ}
    {Ω : Set (Fin n → ℝ)} {E : Fin N → Set (Fin n → ℝ)}
    (hE_disjoint : Pairwise (fun i j : Fin N => Disjoint (E i) (E j)))
    (c : Fin N → ℝ) (f : NonnegSimpleFunction Ω)
    (hf_repr : ∀ x : Fin n → ℝ, ∀ hx : x ∈ Ω,
      f.1 ⟨x, hx⟩ =
        (Finset.univ : Finset (Fin N)).sum
          (fun i : Fin N =>
            c i * Set.indicator (E i) (fun _ : Fin n → ℝ => (1 : ℝ)) x)) :
    (f.2.1.2.2.toFinset.filter (fun r : ℝ => 0 < r)).sum
      (fun r : ℝ =>
        ENNReal.ofReal r * MeasureTheory.volume (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r})))
      =
    ((Finset.univ.image c).filter (fun r : ℝ => 0 < r)).sum
      (fun r : ℝ =>
        ENNReal.ofReal r * MeasureTheory.volume (((↑) : Ω → Fin n → ℝ) '' (f.1 ⁻¹' {r}))) := by
  first
  | exact _root_.helperForLemma_8_4_range_to_coeff_image_on_positive_part
  | solve | apply _root_.helperForLemma_8_4_range_to_coeff_image_on_positive_part <;> assumption

#print axioms recovered_30

lemma recovered_31 {n N : ℕ}
    (c : Fin N → ℝ) (hc_nonneg : ∀ i : Fin N, 0 ≤ c i)
    (E : Fin N → Set (Fin n → ℝ)) :
    ((Finset.univ.image c).filter (fun r : ℝ => 0 < r)).sum
      (fun r : ℝ =>
        ENNReal.ofReal r *
          (Finset.univ.filter (fun i : Fin N => c i = r)).sum
            (fun i : Fin N => MeasureTheory.volume (E i)))
      =
    (Finset.univ : Finset (Fin N)).sum
      (fun i : Fin N => ENNReal.ofReal (c i) * MeasureTheory.volume (E i)) := by
  first
  | exact _root_.helperForLemma_8_4_reindex_double_sum_to_index_sum
  | solve | apply _root_.helperForLemma_8_4_reindex_double_sum_to_index_sum <;> assumption

#print axioms recovered_31

theorem recovered_32 {n N : ℕ} {Ω : Set (Fin n → ℝ)}
    (E : Fin N → Set (Fin n → ℝ))
    (hE_meas : ∀ i : Fin N, MeasurableSet (E i))
    (hE_subset : ∀ i : Fin N, E i ⊆ Ω)
    (hE_disjoint : Pairwise (fun i j : Fin N => Disjoint (E i) (E j)))
    (c : Fin N → ℝ) (hc_nonneg : ∀ i : Fin N, 0 ≤ c i)
    (f : NonnegSimpleFunction Ω)
    (hf_repr : ∀ x : Fin n → ℝ, ∀ hx : x ∈ Ω,
      f.1 ⟨x, hx⟩ =
        (Finset.univ : Finset (Fin N)).sum
          (fun i : Fin N =>
            c i * Set.indicator (E i) (fun _ : Fin n → ℝ => (1 : ℝ)) x)) :
    lebesgueIntegralNonnegSimple f =
      (Finset.univ : Finset (Fin N)).sum
        (fun i : Fin N => ENNReal.ofReal (c i) * MeasureTheory.volume (E i)) := by
  first
  | exact _root_.lemma_8_4
  | solve | apply _root_.lemma_8_4 <;> assumption

#print axioms recovered_32
end Section01
end Chap08



end Recovery_F_4b503581391a3f7250cd2f90
