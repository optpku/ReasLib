/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Orbit averaging for finite group actions

The orbit average of a real-valued function averages its translates with one term per
group element. For measurable actions it is measurable with respect to the invariant
σ-algebra. Under an invariant probability measure, orbit averaging preserves
integrability and almost-everywhere equality, and it preserves the integral over each
invariant measurable set.
-/

public section

open scoped BigOperators

namespace MeasureTheory

universe u v

variable {Ω : Type v}

/-- The average of `Y` over the orbit of each point under the finite group `G`,
counting one term per group element. -/
@[expose] noncomputable def orbitAverage (G : Type u) [Group G] [Fintype G]
    [MulAction G Ω] (Y : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, Y (g • ω)

/-- Evaluating the orbit average gives the sum of the translates divided by the group order. -/
theorem orbitAverage_apply (G : Type u) [Group G] [Fintype G] [MulAction G Ω]
    (Y : Ω → ℝ) (ω : Ω) :
    orbitAverage G Y ω = ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, Y (g • ω) := rfl

/-- The orbit average is pointwise invariant under the measurable action of a finite group. -/
lemma orbitAverage_smul {G : Type u} [Group G] [Fintype G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω]
    (Y : Ω → ℝ) (a : G) (ω : Ω) :
    orbitAverage G Y (a • ω) = orbitAverage G Y ω := by
  -- Reindex the sum by right multiplication to absorb the extra action by `a`.
  simp only [orbitAverage_apply]
  congr 1
  simpa [mul_smul] using
    (Fintype.sum_equiv (Equiv.mulRight a) (fun g : G ↦ Y (g • (a • ω)))
      (fun g : G ↦ Y (g • ω)) fun g ↦ by simp [mul_smul])

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The orbit average of a measurable function is measurable for the σ-algebra of sets
invariant under every group element when each group element acts measurably. -/
lemma measurable_orbitAverage_invariants (G : Type u) [Group G] [Fintype G]
    [MulAction G Ω] [MeasurableConstSMul G Ω] {Y : Ω → ℝ} (hY : Measurable Y) :
    Measurable[⨅ g : G, MeasurableSpace.invariants (g • ·)] (orbitAverage G Y) := by
  -- First record ordinary measurability of the finite average.
  have hOrbitMeas : Measurable (orbitAverage G Y) := by
    fun_prop [orbitAverage]
  -- Then check invariance for each generating action separately.
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro a
  exact ((MeasurableSpace.measurable_invariants_dom).2 ⟨hOrbitMeas, fun t ht ↦ by
    ext ω
    simp [Function.comp, orbitAverage_smul Y a ω]⟩) hs

/-- The orbit average of an integrable function is integrable under an invariant probability measure
when each group element acts measurably. -/
lemma integrable_orbitAverage (G : Type u) [Group G] [Fintype G]
    [MulAction G Ω] [MeasurableConstSMul G Ω] [IsProbabilityMeasure P] [SMulInvariantMeasure G Ω P]
    {Y : Ω → ℝ} (hY : Integrable Y P) :
    Integrable (orbitAverage G Y) P := by
  -- Each translate remains integrable because every group element acts measure-preservingly.
  have hTranslate : ∀ g : G, Integrable (fun ω ↦ Y (g • ω)) P := fun g ↦
    (measurePreserving_smul g P).integrable_comp_of_integrable hY
  -- Finite sums and scalar multiples preserve integrability.
  change Integrable (fun ω ↦ ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, Y (g • ω)) P
  exact (integrable_finsetSum Finset.univ fun g _ ↦ hTranslate g).const_mul _

/-- Composing an integrand with a measure-preserving element of a finite group preserves its
integral over any measurable set invariant under that element in a probability space. -/
private lemma setIntegral_comp_smul_eq_of_invariant {G : Type u} [Group G] [Fintype G]
    [MulAction G Ω] [MeasurableConstSMul G Ω] [IsProbabilityMeasure P] [SMulInvariantMeasure G Ω P]
    (a : G) {Y : Ω → ℝ} {s : Set Ω}
    (hs : MeasurableSet[MeasurableSpace.invariants (a • ·)] s) :
    ∫ ω in s, Y (a • ω) ∂P = ∫ ω in s, Y ω ∂P := by
  have hpreimage := (MeasurableSpace.measurableSet_invariants.mp hs).2
  have h := (measurePreserving_smul a P).setIntegral_preimage_emb
    (MeasurableEquiv.smul a : Ω ≃ᵐ Ω).measurableEmbedding Y s
  rwa [hpreimage] at h

/-- Under a measurable action preserving a probability measure, the orbit average and the
original integrable function have the same integral over each group-invariant measurable set. -/
lemma setIntegral_orbitAverage_eq (G : Type u) [Group G] [Fintype G]
    [MulAction G Ω] [MeasurableConstSMul G Ω] [IsProbabilityMeasure P] [SMulInvariantMeasure G Ω P]
    {Y : Ω → ℝ} (hY : Integrable Y P) {s : Set Ω}
    (hs : MeasurableSet[⨅ g : G, MeasurableSpace.invariants (g • ·)] s) :
    ∫ ω in s, orbitAverage G Y ω ∂P = ∫ ω in s, Y ω ∂P := by
  -- Restricting an integrable translate to `s` keeps it integrable, so linearity applies.
  have hTranslateInt : ∀ a : G, Integrable (fun ω ↦ Y (a • ω)) (P.restrict s) := fun a ↦
    ((measurePreserving_smul a P).integrable_comp_of_integrable hY).integrableOn
  have hInvSet : ∀ a : G, MeasurableSet[MeasurableSpace.invariants (a • ·)] s := fun a ↦
    (MeasurableSpace.measurableSet_iInf.mp hs) a
  have hCard : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    ∫ ω in s, orbitAverage G Y ω ∂P
        = ((Fintype.card G : ℝ)⁻¹) * ∫ ω, ∑ a : G, Y (a • ω) ∂P.restrict s := by
            simpa [orbitAverage] using
              (integral_const_mul ((Fintype.card G : ℝ)⁻¹)
                (fun ω ↦ ∑ a : G, Y (a • ω)) (μ := P.restrict s))
    _ = ((Fintype.card G : ℝ)⁻¹) * ∑ a : G, ∫ ω in s, Y (a • ω) ∂P := by
          rw [integral_finsetSum _ fun a _ ↦ hTranslateInt a]
    _ = ((Fintype.card G : ℝ)⁻¹) * ∑ a : G, ∫ ω in s, Y ω ∂P := by
          congr 2 with a
          exact setIntegral_comp_smul_eq_of_invariant (P := P) (Y := Y) a (hInvSet a)
    _ = ∫ ω in s, Y ω ∂P := by
          simp [hCard]

/-- Under an invariant probability measure and a measurable action of each group element,
orbit averaging preserves almost-everywhere equality. -/
lemma orbitAverage_congr_ae (G : Type u) [Group G] [Fintype G]
    [MulAction G Ω] [MeasurableConstSMul G Ω] [IsProbabilityMeasure P] [SMulInvariantMeasure G Ω P]
    {Y Z : Ω → ℝ} (hYZ : Y =ᵐ[P] Z) :
    orbitAverage G Y =ᵐ[P] orbitAverage G Z := by
  have hTranslateAe :
      ∀ g : G, (fun ω ↦ Y (g • ω)) =ᵐ[P] fun ω ↦ Z (g • ω) := fun g ↦
        QuasiMeasurePreserving.ae_eq_comp
          (measurePreserving_smul g P).quasiMeasurePreserving hYZ
  have hSumAeFinset :
      ∀ s : Finset G,
        ((fun ω ↦ Finset.sum s (fun g ↦ Y (g • ω))) =ᵐ[P]
          (fun ω ↦ Finset.sum s (fun g ↦ Z (g • ω)))) := by
    classical
    -- Sum the translated almost-everywhere equalities over the finite group.
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert g s hg hs =>
        filter_upwards [hTranslateAe g, hs] with ω hgω hsω
        simp [Finset.sum_insert, hg, hgω, hsω]
  have hSumAe : (fun ω ↦ ∑ g : G, Y (g • ω)) =ᵐ[P] fun ω ↦ ∑ g : G, Z (g • ω) :=
    hSumAeFinset Finset.univ
  -- The scalar factor in the average is deterministic, so the sum equality is enough.
  filter_upwards [hSumAe] with ω hω
  simp [orbitAverage, hω]

end MeasureTheory
