/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Coupling
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Couplings on finite spaces and lifting through finite maps

A coupling on finite measurable spaces is characterized by the row and column
sums of its singleton masses. A coupling of two laws pushed forward to a
finite space lifts to a coupling of the original laws by mixing products
of normalized fiber restrictions, using the joint singleton masses as weights.
Pushing that lift forward along the finite map in both coordinates recovers
the given coupling.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

/-- On finite measurable spaces, a coupling is equivalent to matching
the row and column singleton masses of the joint law with the singleton masses of the marginals. -/
lemma isCoupling_iff_singletonMass_finite
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype α] [Fintype β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {ρ : ProbabilityMeasure (α × β)} {μ₁ : ProbabilityMeasure α} {μ₂ : ProbabilityMeasure β} :
    IsCoupling ρ μ₁ μ₂ ↔
      (∀ a : α, ∑ b : β, ((ρ : Measure (α × β)) {(a, b)}) = (μ₁ : Measure α) {a}) ∧
        (∀ b : β, ∑ a : α, ((ρ : Measure (α × β)) {(a, b)}) = (μ₂ : Measure β) {b}) := by
  constructor
  · intro hCoupling
    rcases (isCoupling_iff ρ μ₁ μ₂).1 hCoupling with ⟨hfst, hsnd⟩
    constructor
    · intro a
      -- Proof comment: evaluate the first marginal equality on the singleton `{a}` and rewrite
      -- the preimage of `{a}` under `Prod.fst` as the finite row sum of singleton masses.
      have hfstApply :
          (Measure.map Prod.fst (ρ : Measure (α × β))) {a} =
            ∑ b : β, ((ρ : Measure (α × β)) {(a, b)}) := by
        rw [Measure.map_apply measurable_fst (measurableSet_singleton a)]
        simpa using
          (MeasureTheory.measure_preimage_fst_singleton_eq_sum
            (μ := (ρ : Measure (α × β))) a)
      have hfstSingleton :=
        congrArg (fun ν : ProbabilityMeasure α ↦ ((ν : Measure α) {a})) hfst
      exact hfstApply.symm.trans hfstSingleton
    · intro b
      -- Proof comment: the second marginal equality gives the matching column sum identity.
      have hsndApply :
          (Measure.map Prod.snd (ρ : Measure (α × β))) {b} =
            ∑ a : α, ((ρ : Measure (α × β)) {(a, b)}) := by
        rw [Measure.map_apply measurable_snd (measurableSet_singleton b)]
        simpa using
          (MeasureTheory.measure_preimage_snd_singleton_eq_sum
            (μ := (ρ : Measure (α × β))) b)
      have hsndSingleton :=
        congrArg (fun ν : ProbabilityMeasure β ↦ ((ν : Measure β) {b})) hsnd
      exact hsndApply.symm.trans hsndSingleton
  · rintro ⟨hRows, hCols⟩
    rw [isCoupling_iff]
    constructor
    · -- Proof comment: a finite measure is determined by its singleton masses, so matching every
      -- row sum with the singleton masses of `μ₁` is enough to identify the first marginal.
      apply ProbabilityMeasure.toMeasure_injective
      calc
        Measure.map Prod.fst (ρ : Measure (α × β)) =
            Measure.sum (fun a : α ↦
              (Measure.map Prod.fst (ρ : Measure (α × β))) {a} • Measure.dirac a) := by
                simpa using
                  (Measure.sum_smul_dirac
                    (μ := Measure.map Prod.fst (ρ : Measure (α × β)))).symm
        _ = Measure.sum (fun a : α ↦ ((μ₁ : Measure α) {a}) • Measure.dirac a) := by
              exact congrArg Measure.sum <| funext fun a ↦ by
                have hfstApply :
                    (Measure.map Prod.fst (ρ : Measure (α × β))) {a} =
                      ∑ b : β, ((ρ : Measure (α × β)) {(a, b)}) := by
                  rw [Measure.map_apply measurable_fst (measurableSet_singleton a)]
                  simpa using
                    (MeasureTheory.measure_preimage_fst_singleton_eq_sum
                      (μ := (ρ : Measure (α × β))) a)
                rw [hfstApply, hRows a]
        _ = (μ₁ : Measure α) := Measure.sum_smul_dirac (μ := (μ₁ : Measure α))
    · -- Proof comment: the same atomic reconstruction on the second marginal turns the column
      -- identities into the desired equality with `μ₂`.
      apply ProbabilityMeasure.toMeasure_injective
      calc
        Measure.map Prod.snd (ρ : Measure (α × β)) =
            Measure.sum (fun b : β ↦
              (Measure.map Prod.snd (ρ : Measure (α × β))) {b} • Measure.dirac b) := by
                simpa using
                  (Measure.sum_smul_dirac
                    (μ := Measure.map Prod.snd (ρ : Measure (α × β)))).symm
        _ = Measure.sum (fun b : β ↦ ((μ₂ : Measure β) {b}) • Measure.dirac b) := by
              exact congrArg Measure.sum <| funext fun b ↦ by
                have hsndApply :
                    (Measure.map Prod.snd (ρ : Measure (α × β))) {b} =
                      ∑ a : α, ((ρ : Measure (α × β)) {(a, b)}) := by
                  rw [Measure.map_apply measurable_snd (measurableSet_singleton b)]
                  simpa using
                    (MeasureTheory.measure_preimage_snd_singleton_eq_sum
                      (μ := (ρ : Measure (α × β))) b)
                rw [hsndApply, hCols b]
        _ = (μ₂ : Measure β) := Measure.sum_smul_dirac (μ := (μ₂ : Measure β))

/-- Composing a measure on `α × β` with a kernel that only reads the
first coordinate is the same as composing the first marginal with the original kernel. -/
private lemma compProdMkRight_eq_comp_fst
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure (α × β)) (κ : Kernel α γ) :
    (Kernel.prodMkRight β κ) ∘ₘ μ = κ ∘ₘ μ.fst := by
  -- Proof comment: `prodMkRight` is the comap of `κ` along `Prod.fst`, so after reassociating the
  -- composition only the first marginal of `μ` remains.
  calc
    (Kernel.prodMkRight β κ) ∘ₘ μ
        = (κ ∘ₖ Kernel.deterministic Prod.fst measurable_fst) ∘ₘ μ := by
            rw [Kernel.prodMkRight, Kernel.comp_deterministic_eq_comap]
    _ = κ ∘ₘ ((Kernel.deterministic Prod.fst measurable_fst) ∘ₘ μ) := by
          rw [Measure.comp_assoc]
    _ = κ ∘ₘ μ.fst := by
          rw [Measure.deterministic_comp_eq_map]
          rfl

/-- Composing a measure on `α × β` with a kernel that only reads the
second coordinate is the same as composing the second marginal with the original kernel. -/
private lemma compProdMkLeft_eq_comp_snd
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure (α × β)) (κ : Kernel β γ) :
    (Kernel.prodMkLeft α κ) ∘ₘ μ = κ ∘ₘ μ.snd := by
  -- Proof comment: the left-product kernel is the same comap trick, now through `Prod.snd`.
  calc
    (Kernel.prodMkLeft α κ) ∘ₘ μ
        = (κ ∘ₖ Kernel.deterministic Prod.snd measurable_snd) ∘ₘ μ := by
            rw [Kernel.prodMkLeft, Kernel.comp_deterministic_eq_comap]
    _ = κ ∘ₘ ((Kernel.deterministic Prod.snd measurable_snd) ∘ₘ μ) := by
          rw [Measure.comp_assoc]
    _ = κ ∘ₘ μ.snd := by
          rw [Measure.deterministic_comp_eq_map]
          rfl

section finiteFiberLift

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The normalized restriction of `μ` to the fiber `ρ ⁻¹' {a}`. -/
private def normalizedFiberLaw [Nonempty E]
    (μ : ProbabilityMeasure E) {t : Set E} (ρ : E → t) (a : t) : ProbabilityMeasure E :=
  (μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).normalize

/-- Scaling the normalized fiber law by the mass of its fiber recovers
the corresponding restriction of `μ`. -/
private theorem fiberMass_smul_normalizedFiberLaw_apply
    [Nonempty E] (μ : ProbabilityMeasure E) {t : Set E} (ρ : E → t) (a : t)
    {s : Set E} (hs : MeasurableSet s) :
    (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞) *
        (((normalizedFiberLaw μ ρ a : ProbabilityMeasure E) : Measure E) s)) =
      ((μ : Measure E).restrict (ρ ⁻¹' {a})) s := by
  -- Proof comment: apply the finite-measure identity `mass • normalize = self` on the measurable
  -- set `s`, so the normalization work is paid once at the apply level.
  simpa [normalizedFiberLaw, FiniteMeasure.restrict_measure_eq, hs, smul_eq_mul] using
    congrArg (fun ν : FiniteMeasure E ↦ ((ν : Measure E) s))
      ((MeasureTheory.FiniteMeasure.self_eq_mass_smul_normalize
        (μ := μ.toFiniteMeasure.restrict (ρ ⁻¹' {a}))).symm)

/-- Scaling the normalized fiber law by the mass of its fiber recovers
the corresponding restriction of `μ`. -/
private theorem fiberMass_smul_normalizedFiberLaw_eq_restrict
    [Nonempty E] (μ : ProbabilityMeasure E) {t : Set E} (ρ : E → t) (a : t) :
    (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞) •
        (((normalizedFiberLaw μ ρ a : ProbabilityMeasure E) : Measure E))) =
      (μ : Measure E).restrict (ρ ⁻¹' {a}) := by
  -- Proof comment: the whole-measure statement is just extensionality after the apply-level
  -- normalization identity.
  ext s hs
  simpa [smul_eq_mul] using
    fiberMass_smul_normalizedFiberLaw_apply (μ := μ) (ρ := ρ) a hs

/-- Summing the fiberwise normalized restrictions with their fiber
masses reconstructs the original measure. -/
private theorem sum_smul_normalizedFiberLaw_eq
    [Nonempty E] {t : Set E} [Fintype t] (μ : ProbabilityMeasure E) {ρ : E → t}
    (hρmeas : Measurable ρ) :
    (∑ a : t, (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞) •
        (((normalizedFiberLaw μ ρ a : ProbabilityMeasure E) : Measure E)))) =
      (μ : Measure E) := by
  have hpairwise : (Set.univ : Set t).Pairwise
      (Function.onFun Disjoint fun a : t ↦ ρ ⁻¹' {a}) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 ?_
    intro x hxa hxb
    have hxa' : ρ x = a := by simpa using hxa
    have hxb' : ρ x = b := by simpa using hxb
    exact hab (hxa'.symm.trans hxb')
  have hrestrict :
      ((μ : Measure E).restrict (⋃ a ∈ (Finset.univ : Finset t), ρ ⁻¹' {a})) =
        ∑ a ∈ (Finset.univ : Finset t), (μ : Measure E).restrict (ρ ⁻¹' {a}) := by
    simpa [FiniteMeasure.restrict_measure_eq] using
      congrArg (fun ν : FiniteMeasure E ↦ (ν : Measure E))
        (MeasureTheory.FiniteMeasure.restrict_biUnion_finset
          (μ := μ.toFiniteMeasure) (T := Finset.univ) (s := fun a : t ↦ ρ ⁻¹' {a})
          (by simpa using hpairwise)
          (fun a ↦ hρmeas (measurableSet_singleton a)))
  have hUnion :
      (⋃ a ∈ (Finset.univ : Finset t), ρ ⁻¹' {a}) = Set.univ := by
    ext x
    simp
  calc
    (∑ a : t, (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞) •
        (((normalizedFiberLaw μ ρ a : ProbabilityMeasure E) : Measure E)))) =
        ∑ a ∈ (Finset.univ : Finset t), (μ : Measure E).restrict (ρ ⁻¹' {a}) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      simpa using fiberMass_smul_normalizedFiberLaw_eq_restrict (μ := μ) (ρ := ρ) a
    _ = (μ : Measure E).restrict (⋃ a ∈ (Finset.univ : Finset t), ρ ⁻¹' {a}) := by
      simpa using hrestrict.symm
    _ = (μ : Measure E) := by
      rw [hUnion, Measure.restrict_univ]

/-- The singleton masses of a finite coupling are the row and column
totals of its atom masses. -/
private theorem mapCouplingSingletonMarginals {t : Set E} [Fintype t]
    {P Q : ProbabilityMeasure E} {ρ : E → t} (hρmeas : Measurable ρ)
    {ν : ProbabilityMeasure (t × t)}
    (hν : IsCoupling ν (P.map (f := ρ) hρmeas.aemeasurable) (Q.map (f := ρ) hρmeas.aemeasurable)) :
    (∀ a : t, ∑ b : t, ((ν : Measure (t × t)) {(a, b)}) =
        (((P.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) {a})) ∧
      (∀ b : t, ∑ a : t, ((ν : Measure (t × t)) {(a, b)}) =
        (((Q.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) {b})) :=
  isCoupling_iff_singletonMass_finite.mp hν

/-- The mass of a fiber equals the singleton mass of the pushforward
measure at the corresponding image point. -/
private theorem fiberMass_eq_mapSingleton
    (μ : ProbabilityMeasure E) {t : Set E} {ρ : E → t} (hρmeas : Measurable ρ) (a : t) :
    (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) =
      (((μ.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) {a}) := by
  -- Proof comment: the restricted finite measure has fiber mass equal to the singleton mass of
  -- the corresponding pushforward atom.
  calc
    (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) =
        ((μ.toFiniteMeasure : Measure E) (ρ ⁻¹' {a})) := by
      simpa using congrArg (fun r : ℝ≥0 ↦ (r : ℝ≥0∞))
        ((μ.toFiniteMeasure).restrict_mass (ρ ⁻¹' {a}))
    _ = (μ : Measure E) (ρ ⁻¹' {a}) := by
      simp
    _ = (((μ.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) {a}) := by
      symm
      simpa using
        (MeasureTheory.ProbabilityMeasure.map_apply' (ν := μ) (f := ρ) hρmeas.aemeasurable
          (A := {a}) (measurableSet_singleton a))

/-- Lift a joint law `ν` on a finite image by weighting products of normalized
`ρ`-fiber restrictions of `P` and `Q` by the corresponding atom masses of `ν`. -/
def liftedMapCoupling [hE : Nonempty E] {t : Set E} [Fintype t]
    (P Q : ProbabilityMeasure E) (ρ : E → t) (ν : ProbabilityMeasure (t × t)) :
    Measure (E × E) :=
  ∑ a : t, ∑ b : t,
    (((ν : Measure (t × t)) {(a, b)}) •
      ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
          ProbabilityMeasure (E × E)) : Measure (E × E))))

/-- If `ν` couples the pushforwards of `P` and `Q` under the measurable
finite-subtype map `ρ`, its lift has first marginal `P`. -/
theorem liftedMapCoupling_fst_eq [hE : Nonempty E] {t : Set E} [Fintype t]
    (P Q : ProbabilityMeasure E) {ρ : E → t} (hρmeas : Measurable ρ)
    {ν : ProbabilityMeasure (t × t)}
    (hν : IsCoupling ν (P.map (f := ρ) hρmeas.aemeasurable) (Q.map (f := ρ) hρmeas.aemeasurable)) :
    Measure.map Prod.fst (liftedMapCoupling P Q ρ ν) = (P : Measure E) := by
  rcases mapCouplingSingletonMarginals (hρmeas := hρmeas) hν with ⟨hrows, _⟩
  -- Proof comment: `Prod.fst` collapses each product cell to its first fiber because the second
  -- factor is a probability measure of total mass `1`.
  calc
    Measure.map Prod.fst (liftedMapCoupling P Q ρ ν)
        = ∑ a : t, ∑ b : t,
            ((ν : Measure (t × t)) {(a, b)}) •
              (((normalizedFiberLaw P ρ a : ProbabilityMeasure E) : Measure E)) := by
      rw [liftedMapCoupling, ← Measure.sum_fintype]
      rw [Measure.map_sum measurable_fst.aemeasurable]
      rw [Measure.sum_fintype]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [← Measure.sum_fintype]
      rw [Measure.map_sum measurable_fst.aemeasurable]
      rw [Measure.sum_fintype]
      simp [Measure.sum_fintype, Measure.map_smul, Measure.map_fst_prod]
    _ = ∑ a : t, (∑ b : t, ((ν : Measure (t × t)) {(a, b)})) •
          (((normalizedFiberLaw P ρ a : ProbabilityMeasure E) : Measure E)) := by
      simp_rw [← Finset.sum_smul]
    _ = ∑ a : t, (((P.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) {a}) •
          (((normalizedFiberLaw P ρ a : ProbabilityMeasure E) : Measure E)) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [hrows a]
    _ = ∑ a : t, (((P.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) •
          (((normalizedFiberLaw P ρ a : ProbabilityMeasure E) : Measure E)) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [← fiberMass_eq_mapSingleton (μ := P) (hρmeas := hρmeas) a]
    _ = (P : Measure E) := by
      simpa using sum_smul_normalizedFiberLaw_eq (μ := P) (ρ := ρ) hρmeas

/-- If `ν` couples the pushforwards of `P` and `Q` under the measurable
finite-subtype map `ρ`, its lift has second marginal `Q`. -/
theorem liftedMapCoupling_snd_eq [hE : Nonempty E] {t : Set E} [Fintype t]
    (P Q : ProbabilityMeasure E) {ρ : E → t} (hρmeas : Measurable ρ)
    {ν : ProbabilityMeasure (t × t)}
    (hν : IsCoupling ν (P.map (f := ρ) hρmeas.aemeasurable) (Q.map (f := ρ) hρmeas.aemeasurable)) :
    Measure.map Prod.snd (liftedMapCoupling P Q ρ ν) = (Q : Measure E) := by
  rcases mapCouplingSingletonMarginals (hρmeas := hρmeas) hν with ⟨_, hcols⟩
  -- Proof comment: the second marginal is the symmetric column-sum version of the first one.
  calc
    Measure.map Prod.snd (liftedMapCoupling P Q ρ ν)
        = ∑ a : t, ∑ b : t,
            ((ν : Measure (t × t)) {(a, b)}) •
              (((normalizedFiberLaw Q ρ b : ProbabilityMeasure E) : Measure E)) := by
      rw [liftedMapCoupling, ← Measure.sum_fintype]
      rw [Measure.map_sum measurable_snd.aemeasurable]
      rw [Measure.sum_fintype]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [← Measure.sum_fintype]
      rw [Measure.map_sum measurable_snd.aemeasurable]
      rw [Measure.sum_fintype]
      simp [Measure.sum_fintype, Measure.map_smul, Measure.map_snd_prod]
    _ = ∑ b : t, ∑ a : t,
          ((ν : Measure (t × t)) {(a, b)}) •
            (((normalizedFiberLaw Q ρ b : ProbabilityMeasure E) : Measure E)) := by
      rw [Finset.sum_comm]
    _ = ∑ b : t, (∑ a : t, ((ν : Measure (t × t)) {(a, b)})) •
          (((normalizedFiberLaw Q ρ b : ProbabilityMeasure E) : Measure E)) := by
      simp_rw [← Finset.sum_smul]
    _ = ∑ b : t, (((Q.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) {b}) •
          (((normalizedFiberLaw Q ρ b : ProbabilityMeasure E) : Measure E)) := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [hcols b]
    _ = ∑ b : t, (((Q.toFiniteMeasure.restrict (ρ ⁻¹' {b})).mass : ℝ≥0∞)) •
          (((normalizedFiberLaw Q ρ b : ProbabilityMeasure E) : Measure E)) := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [← fiberMass_eq_mapSingleton (μ := Q) (hρmeas := hρmeas) b]
    _ = (Q : Measure E) := by
      simpa using sum_smul_normalizedFiberLaw_eq (μ := Q) (ρ := ρ) hρmeas

/-- Inside the fiber of `a`, the preimage of a set `s` containing `a`
is the whole fiber. -/
private theorem preimage_inter_fiber_eq_fiber_of_mem
    {t : Set E} {ρ : E → t} {a : t} {s : Set t} (hsa : a ∈ s) :
    ρ ⁻¹' s ∩ ρ ⁻¹' {a} = ρ ⁻¹' {a} := by
  -- Proof comment: every point in the fiber already maps to `a`, so membership in `s` is
  -- automatic once `a ∈ s`.
  ext x
  constructor
  · intro hx
    exact hx.2
  · intro hx
    have hxEq : ρ x = a := by
      simpa using hx
    refine ⟨?_, hx⟩
    simpa [hxEq] using hsa

/-- If `a ∉ s`, then the preimage of `s` is disjoint from the fiber of
`a`. -/
private theorem preimage_inter_fiber_eq_empty_of_notMem
    {t : Set E} {ρ : E → t} {a : t} {s : Set t} (hsa : a ∉ s) :
    ρ ⁻¹' s ∩ ρ ⁻¹' {a} = (∅ : Set E) := by
  -- Proof comment: a point cannot simultaneously map to `a` and to a set excluding `a`.
  ext x
  constructor
  · intro hx
    have hxEq : ρ x = a := by
      simpa using hx.2
    have ha_mem : a ∈ s := by
      simpa [hxEq] using hx.1
    exact (hsa ha_mem).elim
  · intro hx
    simp at hx

/-- Once the fiber of `a` has positive mass, pushing the normalized
fiber law forward along `ρ` gives the Dirac mass at `a`. -/
private theorem map_normalizedFiberLaw_apply_of_fiberMass_ne_zero
    [Nonempty E] (μ : ProbabilityMeasure E) {t : Set E} {ρ : E → t} (hρmeas : Measurable ρ)
    (a : t)
    (ha :
      (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) ≠ 0)
    {s : Set t} (hs : MeasurableSet s) :
    Measure.map ρ (((normalizedFiberLaw μ ρ a : ProbabilityMeasure E) : Measure E)) s =
      Measure.dirac a s := by
  let ν : FiniteMeasure E := μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})
  have hmass :
      (μ : Measure E) (ρ ⁻¹' {a}) = ((ν.mass : ℝ≥0∞)) := by
    -- Proof comment: the fiber mass is exactly the mass of the restricted finite measure.
    calc
      (μ : Measure E) (ρ ⁻¹' {a}) = ((μ.toFiniteMeasure : Measure E) (ρ ⁻¹' {a})) := by
        simp
      _ = ((ν.mass : ℝ≥0∞)) := by
        simpa [ν] using
          (congrArg (fun r : ℝ≥0 ↦ (r : ℝ≥0∞))
            ((μ.toFiniteMeasure).restrict_mass (ρ ⁻¹' {a}))).symm
  have hν_ne : ν ≠ 0 := by
    -- Proof comment: positive fiber mass rules out the zero finite measure, so normalization
    -- reduces to inverse-mass scaling of the restricted fiber measure.
    intro hν
    have hν_mass_zero : ((ν.mass : ℝ≥0∞)) = 0 := by
      simpa [hν]
    exact ha <| by simpa [hmass] using hν_mass_zero
  rw [Measure.map_apply hρmeas hs]
  rw [normalizedFiberLaw, ν.toMeasure_normalize_eq_of_nonzero hν_ne, Measure.smul_apply]
  rw [show ((ν : Measure E) (ρ ⁻¹' s)) = ((μ : Measure E).restrict (ρ ⁻¹' {a}) (ρ ⁻¹' s)) by
        rfl]
  rw [Measure.restrict_apply (hρmeas hs)]
  by_cases hsa : a ∈ s
  · rw [preimage_inter_fiber_eq_fiber_of_mem hsa, hmass]
    have hν_mass_nnreal_ne : ν.mass ≠ 0 := by
      exact (MeasureTheory.FiniteMeasure.mass_nonzero_iff ν).2 hν_ne
    have hν_mass_ne : ((ν.mass : ℝ≥0∞)) ≠ 0 := by
      exact ENNReal.coe_ne_zero.2 ((MeasureTheory.FiniteMeasure.mass_nonzero_iff ν).2 hν_ne)
    have hν_univ_eq : ((ν : Measure E) Set.univ) = ((ν.mass : ℝ≥0∞)) := by
      simpa using (MeasureTheory.FiniteMeasure.ennreal_mass (μ := ν)).symm
    simp [hsa]
    rw [hν_univ_eq]
    rw [ENNReal.coe_inv hν_mass_nnreal_ne]
    exact ENNReal.inv_mul_cancel hν_mass_ne (by simp)
  · rw [preimage_inter_fiber_eq_empty_of_notMem hsa]
    simpa [hsa]

/-- Once the fiber of `a` has positive mass, pushing the normalized
fiber law forward along `ρ` gives the Dirac mass at `a`. -/
private theorem map_normalizedFiberLaw_eq_dirac_of_fiberMass_ne_zero
    [Nonempty E] (μ : ProbabilityMeasure E) {t : Set E} {ρ : E → t} (hρmeas : Measurable ρ)
    (a : t)
    (ha :
      (((μ.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) ≠ 0) :
    Measure.map ρ (((normalizedFiberLaw μ ρ a : ProbabilityMeasure E) : Measure E)) =
      Measure.dirac a := by
  -- Proof comment: this is the extensional wrapper around the apply-level normalized-fiber
  -- pushforward calculation.
  ext s hs
  simpa using map_normalizedFiberLaw_apply_of_fiberMass_ne_zero
    (μ := μ) (hρmeas := hρmeas) a ha hs

/-- If both fiber masses are nonzero, then pushing the corresponding
product fiber law forward by the pair map gives the Dirac mass at that pair. -/
private theorem map_prod_normalizedFiberLaw_eq_dirac_of_fiberMass_ne_zero
    [Nonempty E] {t : Set E} (P Q : ProbabilityMeasure E) {ρ : E → t}
    (hρmeas : Measurable ρ) (a b : t)
    (ha :
      (((P.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) ≠ 0)
    (hb :
      (((Q.toFiniteMeasure.restrict (ρ ⁻¹' {b})).mass : ℝ≥0∞)) ≠ 0) :
    Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
      ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
          ProbabilityMeasure (E × E)) : Measure (E × E))) =
        Measure.dirac (a, b) := by
  have hmap :
      Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
          ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
              ProbabilityMeasure (E × E)) : Measure (E × E))) =
        (Measure.map ρ (((normalizedFiberLaw P ρ a : ProbabilityMeasure E) : Measure E))).prod
          (Measure.map ρ (((normalizedFiberLaw Q ρ b : ProbabilityMeasure E) : Measure E))) := by
    -- Proof comment: rewrite the pair pushforward as the product of the two one-coordinate
    -- pushforwards before collapsing both factors to Dirac masses.
    exact
      (Measure.map_prod_map
        (μa := (((normalizedFiberLaw P ρ a : ProbabilityMeasure E) : Measure E)))
        (μc := (((normalizedFiberLaw Q ρ b : ProbabilityMeasure E) : Measure E)))
        hρmeas hρmeas).symm
  rw [hmap]
  rw [map_normalizedFiberLaw_eq_dirac_of_fiberMass_ne_zero
      (μ := P) (hρmeas := hρmeas) a ha]
  rw [map_normalizedFiberLaw_eq_dirac_of_fiberMass_ne_zero
      (μ := Q) (hρmeas := hρmeas) b hb]
  exact Measure.dirac_prod_dirac

/-- If `ν` couples the pushforwards of `P` and `Q` under the measurable
finite-subtype map `ρ`, applying `ρ` to both coordinates of its lift recovers `ν`. -/
theorem liftedMapCoupling_map_representatives_eq [hE : Nonempty E] {t : Set E} [Fintype t]
    (P Q : ProbabilityMeasure E) {ρ : E → t} (hρmeas : Measurable ρ)
    {ν : ProbabilityMeasure (t × t)}
    (hν : IsCoupling ν (P.map (f := ρ) hρmeas.aemeasurable) (Q.map (f := ρ) hρmeas.aemeasurable)) :
    Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2)) (liftedMapCoupling P Q ρ ν) =
      (ν : Measure (t × t)) := by
  rcases mapCouplingSingletonMarginals (hρmeas := hρmeas) hν with ⟨hrows, hcols⟩
  have hpair_meas : Measurable (fun z : E × E ↦ (ρ z.1, ρ z.2)) := by
    fun_prop
  have hcell_zero_of_left_mass_zero :
      ∀ a b : t,
        (((P.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) = 0 →
          ((ν : Measure (t × t)) {(a, b)}) = 0 := by
    intro a b ha0
    -- Proof comment: if the `a`-fiber has zero mass, then the whole `a`-row of the coupling
    -- vanishes, so in particular the `(a,b)` coefficient is zero.
    have hle :
        ((ν : Measure (t × t)) {(a, b)}) ≤
          ∑ b' : t, ((ν : Measure (t × t)) {(a, b')}) := by
      exact Finset.single_le_sum
        (f := fun b' : t ↦ ((ν : Measure (t × t)) {(a, b')}))
        (fun _ _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ b)
    have hrow0 :
        ∑ b' : t, ((ν : Measure (t × t)) {(a, b')}) = 0 := by
      rw [hrows a, ← fiberMass_eq_mapSingleton (μ := P) (hρmeas := hρmeas) a, ha0]
    exact le_antisymm (by simpa [hrow0] using hle) bot_le
  have hcell_zero_of_right_mass_zero :
      ∀ a b : t,
        (((Q.toFiniteMeasure.restrict (ρ ⁻¹' {b})).mass : ℝ≥0∞)) = 0 →
          ((ν : Measure (t × t)) {(a, b)}) = 0 := by
    intro a b hb0
    -- Proof comment: the same singleton-sum argument on columns kills cells whose `b`-fiber has
    -- zero `Q`-mass.
    have hle :
        ((ν : Measure (t × t)) {(a, b)}) ≤
          ∑ a' : t, ((ν : Measure (t × t)) {(a', b)}) := by
      exact Finset.single_le_sum
        (f := fun a' : t ↦ ((ν : Measure (t × t)) {(a', b)}))
        (fun _ _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ a)
    have hcol0 :
        ∑ a' : t, ((ν : Measure (t × t)) {(a', b)}) = 0 := by
      rw [hcols b, ← fiberMass_eq_mapSingleton (μ := Q) (hρmeas := hρmeas) b, hb0]
    exact le_antisymm (by simpa [hcol0] using hle) bot_le
  have hcell :
      ∀ a b : t,
        Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
            ((((ν : Measure (t × t)) {(a, b)}) •
                ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                    ProbabilityMeasure (E × E)) : Measure (E × E))))) =
          ((ν : Measure (t × t)) {(a, b)}) • Measure.dirac (a, b) := by
    intro a b
    by_cases ha0 :
        (((P.toFiniteMeasure.restrict (ρ ⁻¹' {a})).mass : ℝ≥0∞)) = 0
    · have hcoeff_zero := hcell_zero_of_left_mass_zero a b ha0
      have hmap_smul :
          Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
              ((((ν : Measure (t × t)) {(a, b)}) •
                  ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                      ProbabilityMeasure (E × E)) : Measure (E × E))))) =
            ((ν : Measure (t × t)) {(a, b)}) •
              Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
                ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                    ProbabilityMeasure (E × E)) : Measure (E × E))) := by
        simpa using
          (Measure.map_smul
            (((ν : Measure (t × t)) {(a, b)}))
            ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                ProbabilityMeasure (E × E)) : Measure (E × E)))
            (fun z : E × E ↦ (ρ z.1, ρ z.2))).symm
      rw [hmap_smul]
      simp [hcoeff_zero]
    · by_cases hb0 :
          (((Q.toFiniteMeasure.restrict (ρ ⁻¹' {b})).mass : ℝ≥0∞)) = 0
      · have hcoeff_zero := hcell_zero_of_right_mass_zero a b hb0
        have hmap_smul :
            Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
                ((((ν : Measure (t × t)) {(a, b)}) •
                    ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                        ProbabilityMeasure (E × E)) : Measure (E × E))))) =
              ((ν : Measure (t × t)) {(a, b)}) •
                Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
                  ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                      ProbabilityMeasure (E × E)) : Measure (E × E))) := by
          simpa using
            (Measure.map_smul
              (((ν : Measure (t × t)) {(a, b)}))
              ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                  ProbabilityMeasure (E × E)) : Measure (E × E)))
              (fun z : E × E ↦ (ρ z.1, ρ z.2))).symm
        rw [hmap_smul]
        simp [hcoeff_zero]
      · have hmap_smul :
            Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
                ((((ν : Measure (t × t)) {(a, b)}) •
                    ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                        ProbabilityMeasure (E × E)) : Measure (E × E))))) =
              ((ν : Measure (t × t)) {(a, b)}) •
                Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2))
                  ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                      ProbabilityMeasure (E × E)) : Measure (E × E))) := by
          simpa using
            (Measure.map_smul
              (((ν : Measure (t × t)) {(a, b)}))
              ((((normalizedFiberLaw P ρ a).prod (normalizedFiberLaw Q ρ b) :
                  ProbabilityMeasure (E × E)) : Measure (E × E)))
              (fun z : E × E ↦ (ρ z.1, ρ z.2))).symm
        rw [hmap_smul]
        rw [map_prod_normalizedFiberLaw_eq_dirac_of_fiberMass_ne_zero
          (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) a b ha0 hb0]
  calc
    Measure.map (fun z : E × E ↦ (ρ z.1, ρ z.2)) (liftedMapCoupling P Q ρ ν) =
        ∑ a : t, ∑ b : t, ((ν : Measure (t × t)) {(a, b)}) • Measure.dirac (a, b) := by
      -- Proof comment: map each finite cell separately, then rewrite every mapped cell as the
      -- corresponding weighted Dirac mass on `t × t`.
      rw [liftedMapCoupling, ← Measure.sum_fintype]
      rw [Measure.map_sum hpair_meas.aemeasurable]
      rw [Measure.sum_fintype]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [← Measure.sum_fintype]
      rw [Measure.map_sum hpair_meas.aemeasurable]
      rw [Measure.sum_fintype]
      refine Finset.sum_congr rfl ?_
      intro b hb
      simpa using hcell a b
    _ = ∑ p : t × t, ((ν : Measure (t × t)) {p}) • Measure.dirac p := by
      simpa [Fintype.sum_prod_type]
    _ = (ν : Measure (t × t)) := by
      simpa [Measure.sum_fintype] using
        (Measure.sum_smul_dirac (μ := (ν : Measure (t × t))))

end finiteFiberLift

end ProbabilityTheory
