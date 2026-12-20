/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.FiniteProbabilityMeasure
public import ReasLib.Probability.Entropy.DiscreteKL

/-!
# Relative entropy and weak convergence on finite alphabets

For a fixed reference law on a finite discrete space, relative entropy
is lower semicontinuous in the weak topology on probability measures.
Within the set of laws absolutely continuous with respect to the reference
law, convergence of every singleton mass implies convergence of the
relative entropies.
-/

public section

open Filter InformationTheory MeasureTheory
open scoped BigOperators Topology

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {S : Type v} [MeasurableSpace S]
variable [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]

/-- The singleton KL gap term formed from the real masses of `ν` and the comparison law `μ`. -/
private def singletonKlTerm [Fintype S] (μ ν : ProbabilityMeasure S) (a : S) : ENNReal :=
  ENNReal.ofReal
    (((μ : Measure S).real {a}) * klFun (((ν : Measure S).real {a}) / ((μ : Measure S).real {a})))

omit [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
/-- Under absolute continuity, the discrete KL summand equals the real singleton-mass term. -/
private theorem singletonKlTerm_eq_gapSeriesTerm_of_absolutelyContinuous
    [Fintype S] {μ ν : ProbabilityMeasure S} (h_ac : (ν : Measure S) ≪ (μ : Measure S)) (a : S) :
    ENNReal.ofReal
        (((μ : Measure S) {a}).toReal *
          klFun ((((ν : Measure S) {a}) / ((μ : Measure S) {a})).toReal)) =
      singletonKlTerm μ ν a := by
  by_cases hμa : (μ : Measure S) {a} = 0
  · have hνa : (ν : Measure S) {a} = 0 := h_ac hμa
    -- Proof comment: absolute continuity forces the numerator to vanish on `μ`-null atoms.
    simp [singletonKlTerm, hμa, hνa]
  · -- Proof comment: on positive `μ`-atoms, `ENNReal.toReal_div` converts the ratio to ordinary
    -- real division.
    simp [singletonKlTerm, Measure.real, ENNReal.toReal_div]

/-- The singleton KL sum always gives a lower bound for the full
relative entropy. -/
private theorem sum_singletonKlTerm_le_klDiv [Fintype S]
    (μ ν : ProbabilityMeasure S) :
    (∑ a : S, singletonKlTerm μ ν a) ≤ klDiv (ν : Measure S) (μ : Measure S) := by
  by_cases h_ac : (ν : Measure S) ≪ (μ : Measure S)
  · have hEq := InformationTheory.klDiv_eq_sum_klFun_of_absolutelyContinuous μ ν h_ac
    simp only [singletonKlTerm_eq_gapSeriesTerm_of_absolutelyContinuous h_ac] at hEq
    exact le_of_eq hEq.symm
  · have htop : klDiv (ν : Measure S) (μ : Measure S) = ⊤ := by
      rw [klDiv_eq_lintegral_klFun]
      simp [h_ac]
    simp [htop]

/-- Each singleton KL term depends continuously on the underlying
probability measure. -/
private theorem continuous_singletonKlTerm [Fintype S]
    (μ : ProbabilityMeasure S) (a : S) :
    Continuous fun ν : ProbabilityMeasure S ↦ singletonKlTerm μ ν a := by
  -- Proof comment: `singletonKlTerm` is a fixed continuous real expression of the singleton-mass
  -- coordinate.
  unfold singletonKlTerm
  exact ENNReal.continuous_ofReal.comp <|
    continuous_const.mul <|
      continuous_klFun.comp <|
        (ProbabilityMeasure.continuous_real_singleton (a := a)).div_const _

/-- The relative-entropy rate function `ν ↦ klDiv ν μ` is lower semicontinuous on the space of
probability measures on a finite discrete alphabet. -/
theorem lowerSemicontinuous_relativeEntropyRate
    [Fintype S]
    (μ : ProbabilityMeasure S) :
    LowerSemicontinuous
      (fun ν : ProbabilityMeasure S ↦ klDiv (ν : Measure S) (μ : Measure S)) := by
  classical
  let g : ProbabilityMeasure S → ENNReal := fun ν ↦ ∑ a : S, singletonKlTerm μ ν a
  have hg_cont : Continuous g := by
    -- Proof comment: on a finite alphabet, the finite singleton KL sum is a finite sum of
    -- continuous coordinate terms.
    refine continuous_finsetSum _ fun a _ ↦ ?_
    simpa [g] using continuous_singletonKlTerm (μ := μ) a
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  refine isOpen_iff_mem_nhds.2 ?_
  intro ν hy
  by_cases h_ac : (ν : Measure S) ≪ (μ : Measure S)
  · have hEq : klDiv (ν : Measure S) (μ : Measure S) = g ν := by
      simpa only [g, singletonKlTerm_eq_gapSeriesTerm_of_absolutelyContinuous h_ac] using
        InformationTheory.klDiv_eq_sum_klFun_of_absolutelyContinuous μ ν h_ac
    have hy' : y < g ν := by simpa [hEq] using hy
    have hMem : ν ∈ g ⁻¹' Set.Ioi y := by simpa [g] using hy'
    -- Proof comment: on the finite branch, the continuous singleton KL sum gives an open
    -- superlevel neighborhood, and this neighborhood sits inside the KL superlevel set because
    -- the sum is a global lower bound for `klDiv`.
    refine Filter.mem_of_superset ((hg_cont.lowerSemicontinuous.isOpen_preimage y).mem_nhds hMem) ?_
    intro ρ hρ
    exact lt_of_lt_of_le hρ (sum_singletonKlTerm_le_klDiv μ ρ)
  · obtain ⟨a, hμa, hνa⟩ :=
      exists_singleton_mass_witness_of_not_absolutelyContinuous μ ν h_ac
    have hkl_top : klDiv (ν : Measure S) (μ : Measure S) = ⊤ := by
      rw [klDiv_eq_lintegral_klFun]
      simp [h_ac]
    have hy_top : y < (⊤ : ENNReal) := by simpa [hkl_top] using hy
    have hνa_pos : 0 < (ν : Measure S).real {a} := by
      exact ENNReal.toReal_pos hνa (measure_ne_top _ _)
    have hMem :
        ν ∈ (fun ρ : ProbabilityMeasure S ↦ (ρ : Measure S).real {a}) ⁻¹' Set.Ioi 0 := by
      simpa using hνa_pos
    -- Proof comment: if a `μ`-null singleton keeps positive mass, absolute continuity still
    -- fails, so the KL divergence stays equal to `⊤` on that neighborhood.
    refine Filter.mem_of_superset
      (((ProbabilityMeasure.continuous_real_singleton (a := a)).isOpen_preimage _ isOpen_Ioi).mem_nhds hMem) ?_
    intro ρ hρ
    have hρa_pos : 0 < (ρ : Measure S).real {a} := by simpa using hρ
    have hρa_ne : (ρ : Measure S) {a} ≠ 0 := by
      intro hρa_zero
      simpa [Measure.real, hρa_zero] using hρa_pos.ne'
    have hρ_not_ac : ¬ (ρ : Measure S) ≪ (μ : Measure S) := by
      intro hρ_ac
      exact hρa_ne (hρ_ac hμa)
    have hρ_top : klDiv (ρ : Measure S) (μ : Measure S) = ⊤ := by
      rw [klDiv_eq_lintegral_klFun]
      simp [hρ_not_ac]
    simpa [hρ_top] using hy_top

/-- On the fixed absolutely continuous face of the finite simplex, KL
divergence is continuous along coordinatewise convergence of singleton masses. -/
theorem klDiv_tendsto_of_singletonMassApproximation
    [Fintype S]
    (μ ν : ProbabilityMeasure S) {νn : ℕ → ProbabilityMeasure S}
    (h_ac : (ν : Measure S) ≪ (μ : Measure S))
    (h_ac_n : ∀ n, (νn n : Measure S) ≪ (μ : Measure S))
    (hCoord : ∀ a, Tendsto (fun n ↦ (νn n : Measure S).real {a}) atTop
      (𝓝 ((ν : Measure S).real {a}))) :
    Tendsto (fun n ↦ klDiv (νn n : Measure S) (μ : Measure S)) atTop
      (𝓝 (klDiv (ν : Measure S) (μ : Measure S))) := by
  have hTendsto : Tendsto νn atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_of_forall_real_singleton_tendsto hCoord
  have hEqSeq :
      (fun n ↦ klDiv (νn n : Measure S) (μ : Measure S)) =
        fun n ↦ ∑ a : S, singletonKlTerm μ (νn n) a := by
    funext n
    simpa only [singletonKlTerm_eq_gapSeriesTerm_of_absolutelyContinuous (h_ac_n n)] using
      InformationTheory.klDiv_eq_sum_klFun_of_absolutelyContinuous μ (νn n) (h_ac_n n)
  rw [hEqSeq, show klDiv (ν : Measure S) (μ : Measure S) = ∑ a : S, singletonKlTerm μ ν a by
    simpa only [singletonKlTerm_eq_gapSeriesTerm_of_absolutelyContinuous h_ac] using
      InformationTheory.klDiv_eq_sum_klFun_of_absolutelyContinuous μ ν h_ac]
  -- Proof comment: after rewriting KL as a finite sum of the singleton terms, continuity of each
  -- coordinate term reduces the convergence to `tendsto_finsetSum`.
  exact tendsto_finsetSum _ fun a _ ↦
    ((continuous_singletonKlTerm (μ := μ) a).tendsto ν).comp hTendsto

end ProbabilityTheory
