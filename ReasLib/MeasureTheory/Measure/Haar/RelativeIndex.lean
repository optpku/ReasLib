/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Relative indices and Haar measures of compact and open subgroups -/

public section

section
open MeasureTheory IsLocallyConstant Function

variable {G : Type*} [Group G] {K H : Subgroup G}
variable [TopologicalSpace G] [IsTopologicalGroup G] (hK : @IsCompact G _ K) (hH : @IsOpen G _ H)

/-- A function on a topological group that is invariant under right translation by all elements
of a neighbourhood of 1 is locally constant. -/
@[to_additive] lemma isLocallyConstant_of_eventually_mul {X}
  {f : G → X} (e : ∀ᶠ k in nhds 1, ∀ x, f (x * k) = f x) :
  IsLocallyConstant f := (iff_eventually_eq f).2 (map_mul_left_nhds_one · ▸ e.mono (by tauto))

include hH

lemma finite_quotient_image_of_isCompact {C} (h : @IsCompact G _ C) :
  ((↑) '' C : Set (G ⧸ H)).Finite :=
  (@isCompact_iff_finite _ _ _ (QuotientGroup.discreteTopology hH)).1 (h.image (by tauto))

include hK

@[to_additive relIndex_ne_zero_add] lemma IsCompact.relIndex_ne_zero : H.relIndex K ≠ 0 :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  (Subgroup.quotient_finite_of_isOpen _ hH.preimage_val).card_pos.ne'

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]

/-- For a left invariant Borel measure μ on a Hausdorff topological group, a compact subgroup K
and an open subgroup H, one has [K : H ∩ K]·μ(H ∩ K) = μ(K). -/
@[to_additive] lemma relIndex_mul_measure_inf : H.relIndex K * μ ↑(H ⊓ K) = μ K := by
  have e : MeasurableEmbedding K.subtype := .subtype_coe hK.measurableSet
  simpa [↓e.comap_apply, ↓← Subgroup.coe_map] using! @Subgroup.index_mul_measure _ _ _ _ _
    ⟨hK.relIndex_ne_zero hH⟩ (e.2 hH.measurableSet) _ (.comap μ e)

@[to_additive measure_inter_eq_inv_relIndex_add] lemma measure_inter_eq_inv_relIndex (h : μ K = 1) :
  μ (H ∩ K) = (↑(H.relIndex K))⁻¹ := by
  simp [ENNReal.eq_inv_of_mul_eq_one_left (h ▸ relIndex_mul_measure_inf hK hH μ)]

end

/-! ## Integration over compact open subgroups -/

open AddSubgroup MeasureTheory Set
open scoped Classical

variable {V} {X : Type*} [AddCommGroup V] [MeasurableSpace V] {ν : Measure V} [ν.IsAddLeftInvariant]
  {M L : AddSubgroup V} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [BorelSpace V]

lemma setIntegral_add_mem (F : V → X) {m} : m ∈ M → ∫ x in M, F (m + x) ∂ν = ∫ x in M, F x ∂ν := by
  simp_all [← (measurePreserving_add_left ..).setIntegral_image_emb
    (measurableEmbedding_addLeft m), preimage, add_mem_cancel_left]

/-- Orthogonality of characters: let ν be a translation-invariant Borel measure on V, M an open
subgroup, and χ(x+y) = χ(x)χ(y) for all x, y in V. Then ∫_M χ dν is ν(M) (read as 0 if
infinite) if χ = 1 on M, and 0 otherwise. -/
lemma setIntegral_char (ho : @IsOpen V _ M) {χ : V → ℂ} (h : ∀ x y, χ (x + y) = χ x * χ y) :
    ∫ x in M, χ x ∂ν = ite (∀ x ∈ M, χ x = 1) ↑(ν.real M) 0 := by
  split; simp [setIntegral_congr_fun ho.measurableSet ‹_›]; by_contra
  simp_all [← mul_eq_right₀ this, ← integral_const_mul, ← h, setIntegral_add_mem]

lemma setIntegral_eq_finsum [IsFiniteMeasureOnCompacts ν] [CompleteSpace X] [T2Space V] (hc :
    @IsCompact V _ M) (hL : @IsOpen V _ L) {F : V → X} (hF : ∀ x y : M, -x.1 + y ∈ L → F y = F x) :
    ∫ x in M, F x ∂ν = ν.real (L ∩ M) • ∑ᶠ q : M ⧸ L.addSubgroupOf M, F q.out := by
  have := fintypeOfIndexNeZero (hc.relIndex_ne_zero_add hL)
  rw [setIntegral_congr_fun hc.measurableSet, integral_finsetSum]
  simpa [finsum_eq_sum_of_fintype, Finset.smul_sum, hL.measurableSet] using this.sum_congr _ _
    fun q ↦ setIntegral_add_mem (ν := ν) (indicator L fun _ ↦ F q.out) (-q.out).2
  all_goals intro x h
  exact (integrableOn_const hc.measure_ne_top).indicator (measurable_const_add _ hL.measurableSet)
  have := (@QuotientAddGroup.eq _ _ (L.addSubgroupOf M) · ⟨x, h⟩ |>.symm)
  simp_all [indicator, mem_addSubgroupOf, ← hF _ ⟨x, h⟩]

end
