/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.ChartSobolevDensity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.SmoothHolderBound

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma wkpNorm_order_one_block_eq_sum_partials
    {q : ℝ≥0∞} (ψ : EuclN → ℝ) (Ω : Set EuclN) :
    (∑ β : Fin 1 → Fin d,
        eLpNorm (iterWeakPartial (d := d) q 1 β ψ Ω) q
          (volume.restrict Ω)) =
      ∑ i : Fin d,
        eLpNorm (chosenWeakPartialOrZero (d := d) q i ψ Ω) q
          (volume.restrict Ω) := by
  classical
  have h_unfold : ∀ β : Fin 1 → Fin d,
      eLpNorm (iterWeakPartial (d := d) q 1 β ψ Ω) q (volume.restrict Ω) =
        eLpNorm (chosenWeakPartialOrZero (d := d) q (β 0) ψ Ω) q
          (volume.restrict Ω) := by
    intro β
    have hit :
        iterWeakPartial (d := d) q 1 β ψ Ω =
          chosenWeakPartialOrZero (d := d) q (β 0) ψ Ω := by
      rw [iterWeakPartial_succ]
      simp [iterWeakPartial_zero]
    rw [hit]
  rw [Finset.sum_congr rfl (fun β _ => h_unfold β)]
  let e : (Fin 1 → Fin d) ≃ Fin d :=
    { toFun := fun β => β 0
      invFun := fun i _ => i
      left_inv := fun β => by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        rw [hj]
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e
    (fun β =>
      eLpNorm (chosenWeakPartialOrZero (d := d) q (β 0) ψ Ω) q (volume.restrict Ω))
    (fun i =>
      eLpNorm (chosenWeakPartialOrZero (d := d) q i ψ Ω) q (volume.restrict Ω))
    (fun _ => rfl)

omit [NeZero d] in
private lemma sum_eLpNorm_chosenWeakPartial_le_wkpNorm_two
    (Ω : Set EuclN) (ψ : EuclN → ℝ) :
    (∑ i : Fin d,
        eLpNorm (chosenWeakPartialOrZero (d := d) (2 : ℝ≥0∞) i ψ Ω) 2
          (volume.restrict Ω)) ≤
      iteratedWeakSobolevNorm (d := d) 2 2 ψ Ω := by
  classical
  have hWkpEq :
      iteratedWeakSobolevNorm (d := d) 2 2 ψ Ω =
        ∑ j ∈ Finset.range 3,
          ∑ β : Fin j → Fin d,
            eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) j β ψ Ω) 2
              (volume.restrict Ω) := by
    have h := wkpNorm_eq_sum (d := d) 2 (2 : ℝ≥0∞) ψ Ω
    simpa using h
  have hJ1Block := wkpNorm_order_one_block_eq_sum_partials
    (d := d) (q := (2 : ℝ≥0∞)) ψ Ω
  have h_range3 :
      ∑ j ∈ Finset.range 3,
        ∑ β : Fin j → Fin d,
          eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) j β ψ Ω) 2
            (volume.restrict Ω) =
      (∑ β : Fin 0 → Fin d,
          eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 0 β ψ Ω) 2
            (volume.restrict Ω)) +
        (∑ β : Fin 1 → Fin d,
            eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 1 β ψ Ω) 2
              (volume.restrict Ω)) +
        (∑ β : Fin 2 → Fin d,
            eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 2 β ψ Ω) 2
              (volume.restrict Ω)) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ,
        show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ,
        Finset.sum_range_one]
  rw [hWkpEq, h_range3, ← hJ1Block]
  have hJ0_nonneg :
      0 ≤ (∑ β : Fin 0 → Fin d,
          eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 0 β ψ Ω) 2
            (volume.restrict Ω)) := zero_le
  have hJ2_nonneg :
      0 ≤ (∑ β : Fin 2 → Fin d,
          eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 2 β ψ Ω) 2
            (volume.restrict Ω)) := zero_le
  calc (∑ β : Fin 1 → Fin d,
            eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 1 β ψ Ω) 2
              (volume.restrict Ω))
        ≤ (∑ β : Fin 0 → Fin d,
              eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 0 β ψ Ω) 2
                (volume.restrict Ω)) +
            (∑ β : Fin 1 → Fin d,
                eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 1 β ψ Ω) 2
                  (volume.restrict Ω)) :=
          le_add_of_nonneg_left hJ0_nonneg
      _ ≤ ((∑ β : Fin 0 → Fin d,
              eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 0 β ψ Ω) 2
                (volume.restrict Ω)) +
            (∑ β : Fin 1 → Fin d,
                eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 1 β ψ Ω) 2
                  (volume.restrict Ω))) +
            (∑ β : Fin 2 → Fin d,
                eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 2 β ψ Ω) 2
                  (volume.restrict Ω)) :=
          le_add_of_nonneg_right hJ2_nonneg

omit [NeZero d] in
theorem chartTarget_fderiv_eLpNorm_le_wkpNorm_two
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {u : EuclN → ℝ} (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_compact : HasCompactSupport u) (hu_support : tsupport u ⊆ Ω) :
    eLpNorm (fun y : EuclN => ‖fderiv ℝ u y‖) 2 (volume.restrict Ω) ≤
      iteratedWeakSobolevNorm (d := d) 2 2 u Ω := by
  classical
  have hq_one : (1 : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast (by norm_num : (1 : ℕ) ≤ 2)
  have h_grad_le :=
    Internal.eLpNorm_norm_fderiv_le_sum_eLpNorm_partials (d := d)
      (q := (2 : ℝ≥0∞)) hq_one (μ := volume.restrict Ω) hu_smooth
  have h_each_eq : ∀ i : Fin d,
      eLpNorm (fun y : EuclN => (fderiv ℝ u y) (EuclideanSpace.single i 1)) 2
        (volume.restrict Ω) =
      eLpNorm (chosenWeakPartialOrZero (d := d) (2 : ℝ≥0∞) i u Ω) 2
        (volume.restrict Ω) := fun i =>
    eLpNorm_congr_ae (Chart.EuclideanSubcritical.Internal.classical_partial_ae_eq_chosenWeakPartial_of_smooth
      (d := d) hq_one hΩ_open hu_smooth hu_compact hu_support i)
  have h_step :
      (∑ i : Fin d,
          eLpNorm
            (fun y : EuclN => (fderiv ℝ u y) (EuclideanSpace.single i 1)) 2
            (volume.restrict Ω)) =
        ∑ i : Fin d,
          eLpNorm (chosenWeakPartialOrZero (d := d) (2 : ℝ≥0∞) i u Ω) 2
            (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun i _ => h_each_eq i)
  have h_le_wkp :=
    sum_eLpNorm_chosenWeakPartial_le_wkpNorm_two (d := d) Ω u
  exact h_grad_le.trans (le_of_eq h_step |>.trans h_le_wkp)

omit [NeZero d] in
private lemma sum_eLpNorm_chosenWeakPartial_le_wkpNorm_one_two
    (Ω : Set EuclN) (ψ : EuclN → ℝ) :
    (∑ i : Fin d,
        eLpNorm (chosenWeakPartialOrZero (d := d) (2 : ℝ≥0∞) i ψ Ω) 2
          (volume.restrict Ω)) ≤
      iteratedWeakSobolevNorm (d := d) 1 2 ψ Ω := by
  classical
  have hWkpEq :
      iteratedWeakSobolevNorm (d := d) 1 2 ψ Ω =
        ∑ j ∈ Finset.range 2,
          ∑ β : Fin j → Fin d,
            eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) j β ψ Ω) 2
              (volume.restrict Ω) := by
    have h := wkpNorm_eq_sum (d := d) 1 (2 : ℝ≥0∞) ψ Ω
    simpa using h
  have hJ1Block := wkpNorm_order_one_block_eq_sum_partials
    (d := d) (q := (2 : ℝ≥0∞)) ψ Ω
  have h_range2 :
      ∑ j ∈ Finset.range 2,
        ∑ β : Fin j → Fin d,
          eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) j β ψ Ω) 2
            (volume.restrict Ω) =
      (∑ β : Fin 0 → Fin d,
          eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 0 β ψ Ω) 2
            (volume.restrict Ω)) +
        (∑ β : Fin 1 → Fin d,
            eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 1 β ψ Ω) 2
              (volume.restrict Ω)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ,
        Finset.sum_range_one]
  rw [hWkpEq, h_range2, ← hJ1Block]
  have hJ0_nonneg :
      0 ≤ (∑ β : Fin 0 → Fin d,
          eLpNorm (iterWeakPartial (d := d) (2 : ℝ≥0∞) 0 β ψ Ω) 2
            (volume.restrict Ω)) := zero_le
  exact le_add_of_nonneg_left hJ0_nonneg

omit [NeZero d] in
theorem chartTarget_fderiv_eLpNorm_le_wkpNorm_one_two
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {u : EuclN → ℝ} (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_compact : HasCompactSupport u) (hu_support : tsupport u ⊆ Ω) :
    eLpNorm (fun y : EuclN => ‖fderiv ℝ u y‖) 2 (volume.restrict Ω) ≤
      iteratedWeakSobolevNorm (d := d) 1 2 u Ω := by
  classical
  have hq_one : (1 : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast (by norm_num : (1 : ℕ) ≤ 2)
  have h_grad_le :=
    Internal.eLpNorm_norm_fderiv_le_sum_eLpNorm_partials (d := d)
      (q := (2 : ℝ≥0∞)) hq_one (μ := volume.restrict Ω) hu_smooth
  have h_each_eq : ∀ i : Fin d,
      eLpNorm (fun y : EuclN => (fderiv ℝ u y) (EuclideanSpace.single i 1)) 2
        (volume.restrict Ω) =
      eLpNorm (chosenWeakPartialOrZero (d := d) (2 : ℝ≥0∞) i u Ω) 2
        (volume.restrict Ω) := fun i =>
    eLpNorm_congr_ae (Chart.EuclideanSubcritical.Internal.classical_partial_ae_eq_chosenWeakPartial_of_smooth
      (d := d) hq_one hΩ_open hu_smooth hu_compact hu_support i)
  have h_step :
      (∑ i : Fin d,
          eLpNorm
            (fun y : EuclN => (fderiv ℝ u y) (EuclideanSpace.single i 1)) 2
            (volume.restrict Ω)) =
        ∑ i : Fin d,
          eLpNorm (chosenWeakPartialOrZero (d := d) (2 : ℝ≥0∞) i u Ω) 2
            (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun i _ => h_each_eq i)
  have h_le_wkp :=
    sum_eLpNorm_chosenWeakPartial_le_wkpNorm_one_two (d := d) Ω u
  exact h_grad_le.trans (le_of_eq h_step |>.trans h_le_wkp)

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
