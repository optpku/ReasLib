/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

/-! # Extending Sobolev functions with closed essential support -/

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem chosenWeakPartialOrZero_ae_zero_on_sdiff_tsupport
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ_open : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1p p u Ω)
    (i : Fin d) :
    chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict (Ω \ tsupport u)]
      (fun _ : E => (0 : ℝ)) := by
  rw [EventuallyEq, ae_restrict_sdiff_iff (isClosed_tsupport u).measurableSet]
  exact (chosenWeakPartialOrZero_isWeakPartial_of_mem hu i).ae_zero_off hΩ_open
    (isClosed_tsupport u) ((chosenWeakPartialOrZero_memLp_of_mem hu i).locallyIntegrable hp)
    (Eventually.of_forall fun _ => image_eq_zero_of_notMem_tsupport)

theorem hasWeakPartialDeriv_indicator_chosenWeakPartial_univ
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ_open : IsOpen Ω)
    {u : E → ℝ} (hu_W : DeGiorgi.MemW1p p u Ω)
    (hu_support : tsupport u ⊆ Ω)
    (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i (Ω.indicator (chosenWeakPartialOrZero p i u Ω)) u
      Set.univ := by
  exact (chosenWeakPartialOrZero_isWeakPartial_of_mem hu_W i).extendOfSupport hΩ_open
    ((chosenWeakPartialOrZero_memLp_of_mem hu_W i).locallyIntegrable hp) hu_support

/-- A Sobolev function that vanishes almost everywhere off a closed set in Ω
extends to any larger open set on which it has the same vanishing property.
Only the first-order witness needs to be extended explicitly. Locality and
uniqueness allow the induction to use the derivatives on the larger set. -/
theorem MemWkp.extend_of_ae_zero_off {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V K : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hΩV : Ω ⊆ V)
    (hK : IsClosed K) (hKΩ : K ⊆ Ω) {u : E → ℝ}
    (hu : MemWkp k p u Ω) (hz : u =ᵐ[volume.restrict (V \ K)] fun _ => 0) :
    MemWkp k p u V := by
  induction k generalizing u with
  | zero =>
    rw [MemWkp_zero] at hu ⊢
    have huΩ : MemLp u p ((volume.restrict V).restrict Ω) := by
      rwa [Measure.restrict_restrict_of_subset hΩV]
    apply huΩ.of_restrict_of_ae_zero_off hΩ.measurableSet.nullMeasurableSet
    exact ((ae_restrict_sdiff_iff hK.measurableSet).mp hz).mono fun _ hx hxΩ =>
      hx (mt (@hKΩ _) hxΩ)
  | succ k ih =>
    rw [MemWkp_succ] at hu ⊢
    have he := (indicator_ae_eq_of_ae_zero_on_sdiff hK.measurableSet (g := u) hz).symm
    have hw := (MemW1p_congr_ae hΩ (he.filter_mono
      (ae_mono (Measure.restrict_mono hΩV le_rfl)))).mp hu.1
    have hs : tsupport (K.indicator u) ⊆ K :=
      closure_minimal (support_indicator_subset ..) hK
    have hwV := (MemW1p_congr_ae hV he).mpr
      (((hw.someWitness.extendOfSupport hp hΩ (hs.trans hKΩ)).restrict hV
        (subset_univ _)).memW1p)
    refine ⟨hwV, fun i => ih ?_ ?_⟩
    · exact (MemWkp_congr_ae hp hΩ (chosenWeakPartialOrZero_mono_set_ae hp hΩ hΩV hwV i)).mpr
        (hu.2 i)
    · exact chosenWeakPartialOrZero_ae_zero_on hp (hV.sdiff hK) sdiff_subset hz i

/-- When the support lies in Ω, membership extends to any larger open set. -/
theorem MemWkp.extend_zero {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hΩV : Ω ⊆ V)
    {u : E → ℝ} (hu : MemWkp k p u Ω) (hs : tsupport u ⊆ Ω) :
    MemWkp k p u V := by
  refine hu.extend_of_ae_zero_off hp hΩ hV hΩV (isClosed_tsupport u) hs ?_
  rw [EventuallyEq, ae_restrict_sdiff_iff (isClosed_tsupport u).measurableSet]
  exact Eventually.of_forall fun _ => image_eq_zero_of_notMem_tsupport

/-- Restriction to a neighbourhood of the essential support preserves every
term in the Sobolev norm, including when p is infinite. -/
theorem MemWkp.norm_eq_of_ae_zero_off {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V K : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hΩV : Ω ⊆ V)
    (hK : IsClosed K) (hKΩ : K ⊆ Ω) {u : E → ℝ}
    (hu : MemWkp k p u V) (hz : u =ᵐ[volume.restrict (V \ K)] fun _ => 0) :
    iteratedWeakSobolevNorm k p u V = iteratedWeakSobolevNorm k p u Ω := by
  unfold iteratedWeakSobolevNorm
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun α _ => ?_
  have h := hu.le_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [← eLpNorm_congr_ae (iterWeakPartial_mono_set_ae hp hΩ hΩV α h)]
  apply eLpNorm_restrict_eq_of_ae_zero_on_diff hV.measurableSet hΩ.measurableSet hΩV
  exact (iterWeakPartial_ae_zero_on hp (hV.sdiff hK) sdiff_subset hz α).filter_mono
    (ae_mono (Measure.restrict_mono (sdiff_subset_sdiff_right hKΩ) le_rfl))

/-- Restrict a Sobolev function to an open neighbourhood of its support. -/
theorem MemWkp.restrict_of_tsupport_subset {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hΩV : Ω ⊆ V)
    {u : E → ℝ} (hu : MemWkp k p u V) (hs : tsupport u ⊆ Ω) :
    MemWkp k p u Ω ∧ iteratedWeakSobolevNorm k p u V = iteratedWeakSobolevNorm k p u Ω := by
  refine ⟨hu.mono_set hp hΩ hΩV, hu.norm_eq_of_ae_zero_off hp hΩ hV hΩV (isClosed_tsupport u) hs ?_⟩
  rw [EventuallyEq, ae_restrict_sdiff_iff (isClosed_tsupport u).measurableSet]
  exact Eventually.of_forall fun _ => image_eq_zero_of_notMem_tsupport

/-- Compute the norm on the larger domain from membership on the smaller one. -/
theorem MemWkp.norm_extend_of_ae_zero_off {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V K : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hΩV : Ω ⊆ V)
    (hK : IsClosed K) (hKΩ : K ⊆ Ω) {u : E → ℝ}
    (hu : MemWkp k p u Ω) (hz : u =ᵐ[volume.restrict (V \ K)] fun _ => 0) :
    iteratedWeakSobolevNorm k p u V = iteratedWeakSobolevNorm k p u Ω :=
  (hu.extend_of_ae_zero_off hp hΩ hV hΩV hK hKΩ hz).norm_eq_of_ae_zero_off hp hΩ hV hΩV hK hKΩ hz

/-- Extension by zero is isometric for each order and exponent. -/
theorem MemWkp.norm_extend_zero {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hΩV : Ω ⊆ V)
    {u : E → ℝ} (hu : MemWkp k p u Ω) (hs : tsupport u ⊆ Ω) :
    iteratedWeakSobolevNorm k p u V = iteratedWeakSobolevNorm k p u Ω :=
  ((hu.extend_zero hp hΩ hV hΩV hs).restrict_of_tsupport_subset hp hΩ hV hΩV hs).2

end DifferentialGeometry.Analysis.Sobolev.Euclidean
