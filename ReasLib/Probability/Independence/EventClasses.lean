module

public import Mathlib.Probability.Independence.Basic

public section

open MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} {ι : Type v} {κ : Type w} [MeasurableSpace Ω]

/-- For a finite family of event classes all containing the universal event, independence under
a probability measure is equivalent to the product formula for the intersection of every
whole-family selection of events. -/
theorem iIndepSets_iff_meas_iInter [Fintype ι] (π : ι → Set (Set Ω))
    (h_univ : ∀ i, univ ∈ π i) (μ : Measure Ω := by volume_tac) [IsProbabilityMeasure μ] :
    iIndepSets π μ ↔
      ∀ f : ι → Set Ω, (∀ i, f i ∈ π i) → μ (⋂ i, f i) = ∏ i, μ (f i) := by
  constructor
  · intro h f hf
    exact h.meas_iInter hf
  · intro h
    rw [iIndepSets_iff]
    intro s f hf
    classical
    let g : ι → Set Ω := fun i ↦ if i ∈ s then f i else univ
    have hg : ∀ i, g i ∈ π i := by
      intro i
      by_cases hi : i ∈ s
      · simpa [g, hi] using hf i hi
      · simpa [g, hi] using h_univ i
    have hg_eq := h g hg
    have h_inter : (⋂ i, g i) = ⋂ i ∈ s, f i := by
      ext x
      simp only [Set.mem_iInter]
      constructor
      · intro hx i hi
        simpa only [g, if_pos hi] using hx i
      · intro hx i
        by_cases hi : i ∈ s
        · simpa only [g, if_pos hi] using hx i hi
        · simp [g, hi]
    have h_prod : (∏ i, μ (g i)) = ∏ i ∈ s, μ (f i) := by
      calc
        (∏ i, μ (g i)) = ∏ i, (if i ∈ s then μ (f i) else 1) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ s <;> simp [g, hi, measure_univ]
        _ = ∏ i ∈ s, μ (f i) := Finset.prod_ite_mem_eq s (fun i ↦ μ (f i))
    rw [h_inter, h_prod] at hg_eq
    exact hg_eq

/-- A family of event classes is independent under `μ` exactly when its restriction to the
subtype of each finite set of indices is independent under `μ`. -/
theorem iIndepSets_iff_forall_finset (π : ι → Set (Set Ω))
    (μ : Measure Ω := by volume_tac) :
    iIndepSets π μ ↔ ∀ J : Finset ι, iIndepSets (fun j : J ↦ π j) μ := by
  constructor
  · intro h J
    let g : J → ι := fun j ↦ j
    have hg : Function.Injective g := fun _ _ hij ↦ Subtype.ext hij
    exact iIndepSets.precomp hg h
  · intro h
    rw [iIndepSets_iff]
    intro J f hf
    have hJ : μ (⋂ i ∈ J, f i) = ∏ i ∈ J.attach, μ (f i) := by
      rw [← Set.iInter_subtype (· ∈ J) (fun j : J ↦ f j)]
      exact (h J).meas_iInter (fun j : J ↦ hf j j.property)
    calc
      μ (⋂ i ∈ J, f i) = ∏ i ∈ J.attach, μ (f i) := hJ
      _ = ∏ i ∈ J, μ (f i) := Finset.prod_attach J (fun i ↦ μ (f i))

/-- Suppose each class consists of ambient measurable events and is closed under binary
intersections after adjoining the empty event. The classes are independent under `μ` exactly
when their generated σ-algebras are independent under `μ`. -/
theorem iIndepSets_iff_iIndep_generateFrom
    (π : ι → Set (Set Ω)) (h_meas : ∀ i s, s ∈ π i → MeasurableSet s)
    (h_inter : ∀ i, ∀ s ∈ insert ∅ (π i), ∀ t ∈ insert ∅ (π i), s ∩ t ∈ insert ∅ (π i))
    (μ : Measure Ω := by volume_tac) :
    iIndepSets π μ ↔ iIndep (fun i ↦ MeasurableSpace.generateFrom (π i)) μ := by
  constructor
  · intro h
    have h_le : ∀ i, MeasurableSpace.generateFrom (π i) ≤ ‹MeasurableSpace Ω› := by
      intro i
      exact MeasurableSpace.generateFrom_le fun s hs ↦ h_meas i s hs
    have h_pi : ∀ i, IsPiSystem (π i) := by
      intro i s hs t ht hst
      have hmem : s ∩ t ∈ insert ∅ (π i) :=
        h_inter i s (Set.mem_insert_of_mem _ hs) t (Set.mem_insert_of_mem _ ht)
      rcases Set.mem_insert_iff.mp hmem with h_empty | hmem
      · exact False.elim (hst.ne_empty h_empty)
      · exact hmem
    exact iIndepSets.iIndep h_le π h_pi (fun _ ↦ rfl) h
  · intro h
    rw [iIndepSets_iff]
    intro S f hf
    exact h.iIndepSets'.meas_biInter S fun i hi ↦ MeasurableSpace.measurableSet_generateFrom (hf i hi)

/-- If the event classes `π i` are independent under `μ`, then taking the union of the classes
within each of a pairwise disjoint family of index blocks yields an independent family. -/
theorem iIndepSets_biUnion_of_pairwise_disjoint (π : ι → Set (Set Ω)) (I : κ → Set ι)
    (μ : Measure Ω := by volume_tac) (h_indep : iIndepSets π μ)
    (h_disjoint : Pairwise fun k l ↦ Disjoint (I k) (I l)) :
    iIndepSets (fun k ↦ ⋃ i ∈ I k, π i) μ := by
  rw [iIndepSets_iff]
  intro S B hB
  classical
  have h_exists : ∀ k : S, ∃ i, i ∈ I k ∧ B k ∈ π i := by
    intro k
    simpa [Set.mem_iUnion] using hB k k.property
  let g : S → ι := fun k ↦ Classical.choose (h_exists k)
  have hg_mem : ∀ k : S, g k ∈ I k := by
    intro k
    exact (Classical.choose_spec (h_exists k)).1
  have hBg : ∀ k : S, B k ∈ π (g k) := by
    intro k
    exact (Classical.choose_spec (h_exists k)).2
  have hg_injective : Function.Injective g := by
    intro a b hab
    by_cases h_eq : (a : κ) = b
    · exact Subtype.ext h_eq
    · have hb : g a ∈ I b := by
        rw [hab]
        exact hg_mem b
      exact False.elim (Set.disjoint_left.mp (h_disjoint h_eq) (hg_mem a) hb)
  have hS : iIndepSets (fun k : S ↦ π (g k)) μ := iIndepSets.precomp hg_injective h_indep
  have h_block : μ (⋂ i ∈ S, B i) = ∏ i ∈ S.attach, μ (B i) := by
    rw [← Set.iInter_subtype (· ∈ S) (fun k : S ↦ B k)]
    exact hS.meas_iInter hBg
  calc
    μ (⋂ i ∈ S, B i) = ∏ i ∈ S.attach, μ (B i) := h_block
    _ = ∏ i ∈ S, μ (B i) := Finset.prod_attach S (fun i ↦ μ (B i))

end ProbabilityTheory
