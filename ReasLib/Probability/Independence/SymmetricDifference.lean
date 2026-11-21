module

public import Mathlib.Probability.Independence.Basic

public section

open Set MeasureTheory

namespace ProbabilityTheory

/-- Under a product of probability measures, the event that exactly one coordinate lies in its
designated set is independent of every measurable first-coordinate event if the second
designated set and its complement have equal probability. -/
theorem indepSet_xor_prod_fst_preimage {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S A : Set α) (T : Set β) (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hT : MeasurableSet T) (hbalance : ν T = ν Tᶜ) :
    IndepSet ((S ×ˢ Tᶜ) ∪ (Sᶜ ×ˢ T)) (Prod.fst ⁻¹' A) (μ.prod ν) := by
  have rectangle_mass (U V : Set α) (hV : MeasurableSet V) :
      μ.prod ν ((U ×ˢ Tᶜ) ∪ (V ×ˢ T)) = (μ U + μ V) * ν T := by
    have hdisjoint : Disjoint (U ×ˢ Tᶜ) (V ×ˢ T) := by
      rw [Set.disjoint_left]
      intro x hx hy
      exact (Set.mem_prod.mp hx).2 (Set.mem_prod.mp hy).2
    rw [measure_union hdisjoint (hV.prod hT), Measure.prod_prod, Measure.prod_prod,
      ← hbalance, add_mul]
  have hinter :
      ((S ×ˢ Tᶜ) ∪ (Sᶜ ×ˢ T)) ∩ Prod.fst ⁻¹' A =
        ((A ∩ S) ×ˢ Tᶜ) ∪ ((A ∩ Sᶜ) ×ˢ T) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_prod, Set.mem_preimage]
    tauto
  have hcylinder : μ.prod ν (Prod.fst ⁻¹' A) = μ A := by
    have heq : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set β) := by
      ext x
      simp
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  have hsum : μ (A ∩ S) + μ (A ∩ Sᶜ) = μ A := by
    simpa only [Set.sdiff_eq] using (measure_inter_add_sdiff (μ := μ) A hS)
  refine (indepSet_iff_measure_inter_eq_mul
    ((hS.prod hT.compl).union (hS.compl.prod hT)) (measurable_fst hA) (μ.prod ν)).2 ?_
  rw [hinter, rectangle_mass _ _ (hA.inter hS.compl), hsum, hcylinder,
    rectangle_mass _ _ hS.compl, measure_add_measure_compl hS, measure_univ, one_mul, mul_comm]

end ProbabilityTheory
