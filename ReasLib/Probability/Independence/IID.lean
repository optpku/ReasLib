/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.IdentDistribIndep

/-!
# Independent and identically distributed families

`IsIID` combines independence of a family with pairwise equality in distribution.
An i.i.d. family admits coordinatewise almost everywhere equal measurable
representatives that are still i.i.d. For a finite real-valued i.i.d. family,
pairing any coordinate with the sum of the family gives the same joint law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 2, 5, and 8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v w

variable {Ω : Type u} {E : Type v} {ι : Type w}

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- A family of `E`-valued random variables is i.i.d. if it is independent and every pair of
coordinates has the same distribution. -/
abbrev IsIID (X : ι → Ω → E) (μ : Measure Ω := by volume_tac) : Prop :=
  iIndepFun X μ ∧ ∀ i j, IdentDistrib (X i) (X j) μ μ

/-- The i.i.d. shorthand means independence together with equality in distribution for every pair
of variables in the family. -/
theorem isIID_iff (X : ι → Ω → E) (μ : Measure Ω := by volume_tac) :
    IsIID X μ ↔ iIndepFun X μ ∧ ∀ i j, IdentDistrib (X i) (X j) μ μ :=
  Iff.rfl

/-- An i.i.d. family is independent. -/
theorem IsIID.iIndepFun {X : ι → Ω → E} {μ : Measure Ω} (hX : IsIID X μ) : iIndepFun X μ :=
  hX.1

/-- In an i.i.d. family, any two coordinates are identically distributed. -/
theorem IsIID.identDistrib {X : ι → Ω → E} {μ : Measure Ω} (hX : IsIID X μ) (i j : ι) :
    IdentDistrib (X i) (X j) μ μ :=
  hX.2 i j

/-- An i.i.d. family has an i.i.d. version with measurable coordinates, each agreeing
almost everywhere with the corresponding original coordinate. -/
theorem IsIID.exists_measurable_version {X : ι → Ω → E} {μ : Measure Ω} (hX_iid : IsIID X μ) :
    ∃ Y : ι → Ω → E, (∀ i, Measurable (Y i)) ∧ (∀ i, Y i =ᵐ[μ] X i) ∧ IsIID Y μ := by
  let Y : ι → Ω → E := fun n ↦ (hX_iid.identDistrib n n).aemeasurable_fst.mk (X n)
  have hY_meas : ∀ n, Measurable (Y n) := by
    -- Proof comment: each coordinate is replaced by its canonical measurable representative.
    intro n
    exact ((hX_iid.identDistrib n n).aemeasurable_fst).measurable_mk
  have hY_ae : ∀ n, Y n =ᵐ[μ] X n := by
    -- Proof comment: the measurable representative agrees almost everywhere with the source
    -- coordinate.
    intro n
    exact ((hX_iid.identDistrib n n).aemeasurable_fst).ae_eq_mk.symm
  have hY_indep : ProbabilityTheory.iIndepFun Y μ := by
    -- Proof comment: coordinatewise almost-everywhere equality preserves independence.
    exact hX_iid.iIndepFun.congr (fun n ↦ (hY_ae n).symm)
  have hY_ident : ∀ i j, IdentDistrib (Y i) (Y j) μ μ := by
    -- Proof comment: compare both measurable representatives back to their original
    -- coordinates and compose the distribution equalities.
    intro i j
    have hXi : IdentDistrib (X i) (Y i) μ μ :=
      ((hX_iid.identDistrib i i).aemeasurable_fst).identDistrib_mk
    have hXj : IdentDistrib (X j) (Y j) μ μ :=
      ((hX_iid.identDistrib j j).aemeasurable_fst).identDistrib_mk
    exact hXi.symm.trans ((hX_iid.identDistrib i j).trans hXj)
  exact ⟨Y, hY_meas, hY_ae, ⟨hY_indep, hY_ident⟩⟩

section

open scoped BigOperators

/-- In a finite i.i.d. real family, any two coordinates paired with the total sum have
the same joint distribution. -/
theorem IsIID.identDistrib_coord_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_iid : IsIID X P) (i j : Fin n) :
    IdentDistrib (fun ω ↦ (X i ω, ∑ k : Fin n, X k ω))
      (fun ω ↦ (X j ω, ∑ k : Fin n, X k ω)) P P := by
  let ρ : Fin n ≃ Fin n := Equiv.swap i j
  have hvec :
      IdentDistrib (fun ω ↦ fun k : Fin n ↦ X k ω)
        (fun ω ↦ fun k : Fin n ↦ X (ρ k) ω) P P :=
    IdentDistrib.pi (fun k ↦ hX_iid.identDistrib k (ρ k)) hX_iid.iIndepFun
      (hX_iid.iIndepFun.precomp (g := ρ) ρ.injective)
  let extract : (Fin n → ℝ) → ℝ × ℝ := fun v ↦ (v i, ∑ k : Fin n, v k)
  have hextract_meas : Measurable extract :=
    (measurable_pi_apply i).prodMk
      (Finset.measurable_fun_sum Finset.univ fun k _ ↦ measurable_pi_apply k)
  have hright :
      (extract ∘ fun ω ↦ fun k : Fin n ↦ X (ρ k) ω) =
        fun ω ↦ (X j ω, ∑ k : Fin n, X k ω) := by
    funext ω
    change (X (ρ i) ω, ∑ k : Fin n, X (ρ k) ω) = (X j ω, ∑ k : Fin n, X k ω)
    rw [show ρ i = j from Equiv.swap_apply_left i j,
      Equiv.sum_comp ρ (fun k ↦ X k ω)]
  rw [← hright]
  exact hvec.comp hextract_meas

end
