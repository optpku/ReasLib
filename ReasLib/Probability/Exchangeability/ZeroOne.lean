/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.MeasurableSpace.Exchangeable
public import ReasLib.Probability.Independence.IID

import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.IdentDistribIndep
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# The Hewitt–Savage zero–one law

For a measurable i.i.d. sequence, every event in its exchangeable
sigma-algebra has probability zero or one. The sigma-algebra describes
events determined by the sequence and invariant under finite permutations
of its coordinates.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped symmDiff

universe u v

variable {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The Hewitt–Savage zero–one law. For a measurable i.i.d. sequence under a probability
measure, every event in its exchangeable σ-algebra has probability zero or one. -/
theorem measure_zero_or_one_of_measurableSet_exchangeableSigmaAlgebra_of_isIID
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → E) (hX_meas : ∀ n, Measurable (X n))
    (hX_iid : IsIID X μ) {A : Set Ω}
    (hA : MeasurableSet[exchangeableSigmaAlgebra (Function.swap X)] A) :
    μ A = 0 ∨ μ A = 1 := by
  classical
  let Y : Ω → ℕ → E := Function.swap X
  have hY : Measurable Y := Measurable.of_eval hX_meas
  let ν := μ.map Y
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hY.aemeasurable
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hSstage (n : ℕ) : MeasurableSet[nSymmetricSequenceSigmaAlgebra n] S := by
    rw [exchangeableSequenceSigmaAlgebra_eq_iInf_nSymmetricSequenceSigmaAlgebra,
      MeasurableSpace.measurableSet_iInf] at hS
    exact hS n
  have hS_meas : MeasurableSet S :=
    ((measurableSet_nSymmetricSequenceSigmaAlgebra_iff 0 S).mp (hSstage 0)).1
  have hdense : ν.MeasureDense (measurableCylinders (fun _ : ℕ ↦ E)) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν
      isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm

  have habs (ε : ℝ) (hε : 0 < ε) : |ν.real S - ν.real S ^ 2| ≤ 4 * ε := by
    obtain ⟨C, hC, _, hclose⟩ := hdense.fin_meas_approx hS_meas (measure_ne_top ν S) ε hε
    have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    let s := measurableCylinders.finset hC
    let B := measurableCylinders.set hC
    have hB : MeasurableSet B := measurableCylinders.measurableSet hC
    have hC_eq : C = cylinder s B := measurableCylinders.eq_cylinder hC

    -- Move the cylinder's support to a disjoint block inside a finite prefix.
    let k := s.sup id + 1
    have hi_lt (i : s) : (i : ℕ) < k :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)
    let shift : ℕ ↪ ℕ := ⟨fun i ↦ i + k, fun _ _ h ↦ Nat.add_right_cancel h⟩
    let t := s.map shift
    have hst : Disjoint s t := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hjt
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hjt
      have hj_lt := hi_lt ⟨shift i, hj⟩
      change i + k < k at hj_lt
      omega
    let left (i : s) : Fin (2 * k) := ⟨i, by have := hi_lt i; omega⟩
    let right (i : s) : Fin (2 * k) := ⟨shift i, by
      have := hi_lt i
      change (i : ℕ) + k < 2 * k
      omega⟩
    obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair left right
      (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun _ _ h ↦ Subtype.ext (shift.injective (congrArg Fin.val h)))
    let P := permutePrefix (E := E) (2 * k) ρ
    let C' := P ⁻¹' C
    have hPS : P ⁻¹' S = S :=
      ((measurableSet_nSymmetricSequenceSigmaAlgebra_iff (2 * k) S).mp
        (hSstage (2 * k))).2 ρ
    let σ : Equiv.Perm ℕ := ρ.extendDomain Fin.equivSubtype
    have hP_meas : Measurable P :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
    have hC'_meas : MeasurableSet C' := hP_meas hC_meas

    -- Independence and identical marginals make the full sequence law invariant.
    have hdist : IdentDistrib Y (P ∘ Y) μ μ :=
      IdentDistrib.pi (fun i ↦ hX_iid.identDistrib i (σ i)) hX_iid.iIndepFun
        (hX_iid.iIndepFun.precomp (g := σ) σ.injective)
    have hmass (D : Set (ℕ → E)) (hD : MeasurableSet D) : ν (P ⁻¹' D) = ν D := by
      change (μ.map Y) (P ⁻¹' D) = (μ.map Y) D
      rw [Measure.map_apply hY (hP_meas hD), Measure.map_apply hY hD]
      exact (hdist.measure_mem_eq hD).symm
    have hC'_mass : ν C' = ν C := hmass C hC_meas
    have hdiff_mass : ν (S ∆ C') = ν (S ∆ C) := by
      calc
        ν (S ∆ C') = ν (P ⁻¹' (S ∆ C)) := by rw [Set.preimage_symmDiff, hPS]
        _ = ν (S ∆ C) := hmass (S ∆ C) (hS_meas.symmDiff hC_meas)

    -- The translated cylinder tests precisely the coordinates of the second block.
    let j (i : s) : t := ⟨shift i, Finset.mem_map.mpr ⟨i, i.2, rfl⟩⟩
    let restrictShift (z : t → E) (i : s) : E := z (j i)
    have hrestrictShift : Measurable restrictShift :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (j i)
    have hC'_eq : C' = cylinder t (restrictShift ⁻¹' B) := by
      have hrestrict (x : ℕ → E) : s.restrict (P x) = restrictShift (t.restrict x) := by
        funext i
        change permutePrefix (2 * k) ρ x (left i) = x (right i)
        rw [permutePrefix_eval_fin, hρ i]
      change P ⁻¹' C = _
      conv_lhs => rw [hC_eq]
      ext x
      change s.restrict (P x) ∈ B ↔ restrictShift (t.restrict x) ∈ B
      rw [hrestrict]
    have hinter : ν (C ∩ C') = ν C * ν C' := by
      have hind := iIndepFun.indepFun_finset s t hst hX_iid.iIndepFun hX_meas
      change (μ.map Y) (C ∩ C') = (μ.map Y) C * (μ.map Y) C'
      rw [Measure.map_apply hY (hC_meas.inter hC'_meas),
        Measure.map_apply hY hC_meas, Measure.map_apply hY hC'_meas,
        Set.preimage_inter, hC_eq, hC'_eq]
      exact hind.measure_inter_preimage_eq_mul B (restrictShift ⁻¹' B) hB (hrestrictShift hB)

    let p := ν.real S
    let c := ν.real C
    have hdiff : ν.real (S ∆ C) ≤ ε := by
      have h := (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).2 hclose
      rw [ENNReal.toReal_ofReal hε.le] at h
      exact h.le
    have hdiff' : ν.real (S ∆ C') ≤ ε := by
      simpa only [Measure.real_def, hdiff_mass] using hdiff
    have hpc : |p - c| ≤ ε :=
      (abs_measureReal_sub_le_measureReal_symmDiff hS_meas.nullMeasurableSet
        hC_meas.nullMeasurableSet).trans hdiff
    have hinter_real : ν.real (C ∩ C') = c ^ 2 := by
      simp only [Measure.real_def, hinter, hC'_mass, ENNReal.toReal_mul, c, pow_two]
    have hsubset : S ∆ (C ∩ C') ⊆ (S ∆ C) ∪ (S ∆ C') := by
      intro x
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union]
      tauto
    have hpc₂ : |p - c ^ 2| ≤ 2 * ε := by
      calc
        |p - c ^ 2| ≤ ν.real (S ∆ (C ∩ C')) := by
          rw [← hinter_real]
          exact abs_measureReal_sub_le_measureReal_symmDiff hS_meas.nullMeasurableSet
            (hC_meas.inter hC'_meas).nullMeasurableSet
        _ ≤ ν.real ((S ∆ C) ∪ (S ∆ C')) := measureReal_mono hsubset
        _ ≤ ν.real (S ∆ C) + ν.real (S ∆ C') := measureReal_union_le _ _
        _ ≤ 2 * ε := by linarith
    have hsum : |c + p| ≤ 2 := by
      have hc0 : 0 ≤ c := measureReal_nonneg
      have hp0 : 0 ≤ p := measureReal_nonneg
      have hc1 : c ≤ 1 := measureReal_le_one
      have hp1 : p ≤ 1 := measureReal_le_one
      rw [abs_of_nonneg (add_nonneg hc0 hp0)]
      linarith
    have hsquare : |c ^ 2 - p ^ 2| ≤ 2 * ε := by
      rw [show c ^ 2 - p ^ 2 = (p - c) * (-(c + p)) by ring, abs_mul, abs_neg]
      calc
        |p - c| * |c + p| ≤ ε * 2 :=
          mul_le_mul hpc hsum (abs_nonneg _) hε.le
        _ = 2 * ε := mul_comm _ _
    calc
      |p - p ^ 2| = |(p - c ^ 2) + (c ^ 2 - p ^ 2)| := by ring_nf
      _ ≤ |p - c ^ 2| + |c ^ 2 - p ^ 2| := abs_add_le _ _
      _ ≤ 4 * ε := by linarith

  have hp_eq : ν.real S - ν.real S ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < |ν.real S - ν.real S ^ 2| := abs_pos.mpr hne
    have h := habs (|ν.real S - ν.real S ^ 2| / 8) (by positivity)
    linarith
  have hp_mul : ν.real S * (1 - ν.real S) = 0 := by
    calc
      _ = ν.real S - ν.real S ^ 2 := by ring
      _ = 0 := hp_eq
  change μ (Y ⁻¹' S) = 0 ∨ μ (Y ⁻¹' S) = 1
  rw [← Measure.map_apply hY hS_meas]
  change ν S = 0 ∨ ν S = 1
  rcases mul_eq_zero.mp hp_mul with hp | hp
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff (ν S)).mp hp).resolve_right (measure_ne_top ν S))
  · have hp_one : ν.real S = 1 := (sub_eq_zero.mp hp).symm
    exact Or.inr ((ENNReal.toReal_eq_one_iff (ν S)).mp hp_one)
