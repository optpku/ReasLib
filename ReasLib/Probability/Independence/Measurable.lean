/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measurability and independence

Functions measurable with respect to their respective independent sigma-algebras
form an independent family. Taking coordinatewise preimages of measurable sets
under independent measurable functions gives independent events. Two independent
families with almost everywhere measurable coordinates also form an independent
family of pairs when their full product-valued maps are independent of one another.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 2, 5, and 8.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} {ι : Type v}
variable [MeasurableSpace Ω]
variable {m : ι → MeasurableSpace Ω} {β : ι → Type w}
variable [∀ i, MeasurableSpace (β i)]

/-- If the σ-algebras `m i` are jointly independent under `μ` and each `X i` is measurable
with respect to `m i`, then the functions `X i` are jointly independent under `μ`. -/
theorem iIndepFun_of_measurable_of_iIndep (μ : Measure Ω) {X : ∀ i, Ω → β i}
    (hm : iIndep m μ) (hX : ∀ i, Measurable[m i] (X i)) :
    iIndepFun X μ := by
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le hm fun i ↦ (hX i).comap_le

/-- Two coordinatewise almost-everywhere measurable independent families form an independent
family of pairs if the two full product-valued maps are independent. -/
theorem iIndepFun.prodMk_of_indepFun
    {F G : Type*} [MeasurableSpace F] [MeasurableSpace G]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → F} {U : ι → Ω → G}
    (hX_iIndep : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hU_iIndep : iIndepFun U μ) (hU_meas : ∀ i, AEMeasurable (U i) μ)
    (h_seq_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ U i ω) μ) :
    iIndepFun (fun i ω ↦ (X i ω, U i ω)) μ := by
  classical
  rw [iIndepFun_iff_finset]
  intro s
  have hX_restrict : iIndepFun (s.restrict X) μ := hX_iIndep.restrict s
  have hU_restrict : iIndepFun (s.restrict U) μ := hU_iIndep.restrict s
  rw [iIndepFun_iff_map_fun_eq_pi_map]
  · change μ.map (fun ω (i : s) ↦ (X i ω, U i ω)) =
      Measure.pi (fun i : s ↦ μ.map (fun ω ↦ (X i ω, U i ω)))
    let φ : (ι → F) → (s → F) := fun f i ↦ f i
    let ψ : (ι → G) → (s → G) := fun f i ↦ f i
    have h_indep_restrict :
        IndepFun (fun ω (i : s) ↦ X i ω) (fun ω (i : s) ↦ U i ω) μ := by
      have hφ : Measurable φ := by
        fun_prop
      have hψ : Measurable ψ := by
        fun_prop
      exact h_seq_indep.comp hφ hψ
    have h_map_eq :
        μ.map (fun ω ↦ (fun i : s ↦ X i ω, fun i : s ↦ U i ω)) =
          (Measure.pi fun i : s ↦ μ.map (X i)).prod
            (Measure.pi fun i : s ↦ μ.map (U i)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
        (AEMeasurable.of_eval fun i : s ↦ hX_meas i)
        (AEMeasurable.of_eval fun i : s ↦ hU_meas i)).mp h_indep_restrict,
        (iIndepFun_iff_map_fun_eq_pi_map fun i : s ↦ hX_meas i).mp hX_restrict,
        (iIndepFun_iff_map_fun_eq_pi_map fun i : s ↦ hU_meas i).mp hU_restrict]
    have h_pair_map_eq (i : s) :
        μ.map (fun ω ↦ (X i ω, U i ω)) = (μ.map (X i)).prod (μ.map (U i)) := by
      have h_indep_i : X i ⟂ᵢ[μ] U i := by
        exact h_seq_indep.comp (measurable_pi_apply (i : ι)) (measurable_pi_apply (i : ι))
      rw [(indepFun_iff_map_prod_eq_prod_map_map
        (hX_meas i) (hU_meas i)).mp h_indep_i]
    let e := MeasurableEquiv.arrowProdEquivProdArrow F G s
    have h_pair_vec_aemeasurable : AEMeasurable (fun ω (i : s) ↦ (X i ω, U i ω)) μ :=
      AEMeasurable.of_eval fun i : s ↦
        (hX_meas i).prodMk (hU_meas i)
    rw [← e.map_measurableEquiv_injective.eq_iff]
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable h_pair_vec_aemeasurable]
    change μ.map (fun ω ↦ (fun i : s ↦ X i ω, fun i : s ↦ U i ω)) =
      Measure.map e (Measure.pi (fun i : s ↦ μ.map (fun ω ↦ (X i ω, U i ω))))
    refine h_map_eq.trans ?_
    symm
    calc
      Measure.map e (Measure.pi fun i : s ↦ μ.map (fun ω ↦ (X i ω, U i ω)))
          = Measure.map e (Measure.pi fun i : s ↦ (μ.map (X i)).prod (μ.map (U i))) := by
              simp [h_pair_map_eq]
      _ = (Measure.pi fun i : s ↦ μ.map (X i)).prod (Measure.pi fun i : s ↦ μ.map (U i)) :=
            (measurePreserving_arrowProdEquivProdArrow F G s
              (fun i : s ↦ μ.map (X i)) (fun i : s ↦ μ.map (U i))).map_eq
  · intro i
    simpa [Finset.restrict] using
      ((hX_meas i).prodMk (hU_meas i) :
        AEMeasurable (fun ω ↦ (X i ω, U i ω)) μ)

/-- Taking measurable preimages coordinatewise along independent measurable functions gives
an independent family of events. -/
lemma iIndepFun.iIndepSet_preimage
    {E : Type*} [MeasurableSpace E] (μ : Measure Ω) (Y : ι → Ω → E)
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y μ)
    (s : ι → Set E) (hs : ∀ n, MeasurableSet (s n)) :
    iIndepSet (fun n ↦ Y n ⁻¹' s n) μ := by
  -- Proof comment: reduce set independence to the finite-product identity already packaged for
  -- independent random variables.
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter fun i => by
    simpa using (hY_meas i) (hs i)]
  intro t
  simpa using hY_indep.measure_inter_preimage_eq_mul t fun i _ ↦ hs i

end ProbabilityTheory
