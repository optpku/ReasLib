/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.MeasureTheory.Measure.WithDensity

/-!
# Densities of finite products on the real line

For finitely many σ-finite measures with measurable densities relative
to real Lebesgue measure, the product measure has a density relative to
product Lebesgue measure. At each point the density is the product of
the coordinate densities evaluated at the corresponding coordinates.
-/

public section

open scoped BigOperators ENNReal

namespace MeasureTheory.Measure

/-- On `Fin n`, the product of the coordinate density measures has density given by the
product of the coordinate densities with respect to product Lebesgue measure. -/
private lemma piMarginalDensitiesFin_eq_withDensity_prodDensity {n : ℕ}
    (g : Fin n → ℝ → ENNReal) (hg : ∀ i, Measurable (g i))
    [∀ i, SigmaFinite (volume.withDensity (g i))] :
    Measure.pi (fun i ↦ volume.withDensity (g i)) =
      volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i, g i (x i)) := by
  induction n with
  | zero =>
      -- In dimension `0`, both sides are the unit mass on the unique point.
      calc
        Measure.pi (fun i : Fin 0 ↦ volume.withDensity (g i))
            = Measure.dirac (fun i ↦ i.elim0) := by
                simpa using
                  (Measure.pi_of_empty
                    (μ := fun i : Fin 0 ↦ volume.withDensity (g i))
                    (x := fun i ↦ i.elim0))
        _ = (volume : Measure (Fin 0 → ℝ)) := by
              simpa using
                (Measure.volume_pi_eq_dirac
                  (α := fun _ : Fin 0 ↦ ℝ) (x := fun i ↦ i.elim0)).symm
        _ = volume.withDensity (fun x : Fin 0 → ℝ ↦ ∏ i : Fin 0, g i (x i)) := by
              simp
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
      have htail_meas :
          Measurable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, g i.succ (x i)) := by
        exact Finset.measurable_prod Finset.univ fun i _ ↦
          (hg i.succ).comp (continuous_apply i).measurable
      have hprod_meas :
          Measurable (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), g i (x i)) := by
        exact Finset.measurable_prod Finset.univ fun i _ ↦
          (hg i).comp (continuous_apply i).measurable
      have htail :
          Measure.pi (fun i : Fin n ↦ volume.withDensity (g i.succ)) =
            volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i, g i.succ (x i)) :=
        ih (g := fun i : Fin n ↦ g i.succ) (hg := fun i ↦ hg i.succ)
      -- Split off the first coordinate and transport the product density.
      apply (MeasurableEmbedding.map_injective e.measurableEmbedding)
      calc
        Measure.map e (Measure.pi (fun i : Fin (n + 1) => volume.withDensity (g i)))
            = (volume.withDensity (g 0)).prod
                (Measure.pi (fun i : Fin n => volume.withDensity (g i.succ))) := by
              simpa [e] using
                (measurePreserving_piFinSuccAbove
                  (fun i : Fin (n + 1) => volume.withDensity (g i)) 0).map_eq
        _ = (volume.withDensity (g 0)).prod
              (volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, g i.succ (x i))) := by
              rw [htail]
        _ = ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity
              (fun z : ℝ × (Fin n → ℝ) => g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i)) := by
              -- Local instance justification (proof-local temporary data): the binary density formula needs SFinite for the weighted tail, inherited from its product measure.
              haveI : SFinite
                  (volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i, g i.succ (x i))) := by
                rw [← htail]
                infer_instance
              rw [prod_withDensity (hg 0) htail_meas]
        _ = Measure.map e
              (volume.withDensity (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), g i (x i))) := by
              symm
              calc
                Measure.map e
                    (volume.withDensity (fun x : Fin (n + 1) → ℝ ↦
                      ∏ i : Fin (n + 1), g i (x i))) =
                    (volume : Measure (ℝ × (Fin n → ℝ))).withDensity
                      (fun z ↦ ∏ i : Fin (n + 1), g i (e.symm z i)) :=
                  MeasurePreserving.map_withDensity_equiv (e := e)
                    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
                    _ hprod_meas
                _ = _ := by
                  rw [Measure.volume_eq_prod ℝ (Fin n → ℝ)]
                  apply congrArg (Measure.withDensity
                    ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))))
                  funext z
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
                    Fin.prod_univ_succ, Fin.zero_succAbove, Fin.cons_zero, Fin.cons_succ]

/-- The finite product of measures with measurable coordinate densities relative to Lebesgue
measure has density given by the product of those densities relative to product Lebesgue measure,
provided each coordinate measure is sigma-finite. -/
theorem pi_withDensity_volume {α : Type*} [Fintype α]
    (g : α → ℝ → ENNReal) (hg : ∀ i, Measurable (g i))
    [∀ i, SigmaFinite (volume.withDensity (g i))] :
    Measure.pi (fun i ↦ volume.withDensity (g i)) =
      volume.withDensity (fun x : α → ℝ ↦ ∏ i, g i (x i)) := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hprod_meas :
      Measurable (fun x : Fin (Fintype.card α) → ℝ ↦ ∏ i, g (e i) (x i)) := by
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      (hg (e i)).comp (continuous_apply i).measurable
  -- Reindex once to `Fin (card α)` and reuse the canonical finite-dimensional normalization.
  calc
    Measure.pi (fun i ↦ volume.withDensity (g i))
        = Measure.map (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e)
            (Measure.pi (fun i : Fin (Fintype.card α) ↦ volume.withDensity (g (e i)))) := by
          symm
          simpa [e] using
            (measurePreserving_piCongrLeft
              (fun i : α ↦ volume.withDensity (g i)) e).map_eq
    _ = Measure.map (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e)
          (volume.withDensity
            (fun x : Fin (Fintype.card α) → ℝ ↦ ∏ i, g (e i) (x i))) := by
          rw [piMarginalDensitiesFin_eq_withDensity_prodDensity
            (g := fun i : Fin (Fintype.card α) ↦ g (e i))
            (hg := fun i ↦ hg (e i))]
    _ = volume.withDensity (fun x : α → ℝ ↦ ∏ i, g i (x i)) := by
          calc
            Measure.map (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e)
                (volume.withDensity (fun x : Fin (Fintype.card α) → ℝ ↦
                  ∏ i, g (e i) (x i))) =
                volume.withDensity (fun y : α → ℝ ↦
                  ∏ i, g (e i) ((MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e).symm y i)) :=
              MeasurePreserving.map_withDensity_equiv
                (e := MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e)
                (volume_measurePreserving_piCongrLeft (fun _ : α ↦ ℝ) e) _ hprod_meas
            _ = _ := by
              apply congrArg (Measure.withDensity (volume : Measure (α → ℝ)))
              funext y
              calc
                _ = ∏ i, g (e i) (y (e i)) := by
                  apply Finset.prod_congr rfl
                  intro i _
                  change g (e i) ((Equiv.piCongrLeft (fun _ : α ↦ ℝ) e).symm y i) =
                    g (e i) (y (e i))
                  rw [Equiv.piCongrLeft_symm_apply]
                _ = ∏ j, g j (y j) := e.prod_comp (fun j ↦ g j (y j))

end MeasureTheory.Measure
