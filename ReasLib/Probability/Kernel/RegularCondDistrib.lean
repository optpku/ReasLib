/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Condexp

/-!
# Regular conditional distributions

A regular conditional distribution given a sub-σ-algebra is a Markov kernel
measurable in that σ-algebra whose evaluations agree almost surely with the
corresponding conditional probabilities. It disintegrates the joint law of the
input and the observable, and integrates measurable, integrable tests to give
conditional expectations.

For a finite measure and an observable with standard Borel target, the module
proves existence of such a kernel. It also relates this construction to conditional
distributions along a random variable and to pushforwards of conditional expectation
kernels.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 8.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

universe u v w

variable {Ω : Type u} {E : Type v} [mE : MeasurableSpace E]

namespace ProbabilityTheory

/-- A kernel `κ : Kernel[m, mE] Ω E` is a regular conditional
distribution of `Y` given the sub-σ-algebra `m` if it is a Markov kernel and, for every
measurable `B ⊆ E`, the section `ω ↦ κ ω B` agrees `P`-almost surely with the conditional
probability `P[Y ∈ B | m]`. When `m` lies below the ambient σ-algebra and `Y` is measurable,
this almost-sure equality is equivalent to the integral identity
`∫ ω in A, (κ ω).real B ∂P = P.real (A ∩ Y ⁻¹' B)` for every `m`-measurable set `A`
and every measurable set `B`. -/
class IsRegularCondDistrib
    {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ) [IsFiniteMeasure P] (m : MeasurableSpace Ω)
    (Y : Ω → E) (κ : @Kernel Ω E m mE) : Prop
    extends IsMarkovKernel κ where
  /-- The conditioning σ-algebra is a sub-σ-algebra of the ambient one. -/
  le_ambient : m ≤ mΩ
  /-- The conditioned variable is measurable. -/
  measurable_Y : @Measurable Ω E mΩ mE Y
  /-- For each measurable set `B`, the kernel section `ω ↦ κ ω B` realizes the conditional
  probability of the event `{Y ∈ B}` given `m`. -/
  ae_eq_conditionalProbability :
    ∀ ⦃B : Set E⦄, MeasurableSet B →
      (fun ω ↦ (κ ω).real B) =ᵐ[P] P⟦Y ⁻¹' B | m⟧

namespace IsRegularCondDistrib

variable [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
variable {Y : Ω → E} {κ : Kernel[m, mE] Ω E}

/-- A regular conditional distribution disintegrates the joint law of `(id, Y)` over the trimmed
base measure. The pushforward of `P` by `ω ↦ (ω, Y ω)` into the product of the conditioning
and codomain σ-algebras is the composition product of its first marginal `P.trim hm`
and `κ`, where `hm` is the inclusion of the conditioning σ-algebra in the ambient one. -/
instance instIsCondKernel [hκ : IsRegularCondDistrib P m Y κ] :
    (@Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω ↦ (ω, Y ω)) P).IsCondKernel κ where
  disintegrate := by
    have hm : m ≤ mΩ := hκ.le_ambient
    have hY : @Measurable Ω E mΩ mE Y := hκ.measurable_Y
    have h_id : Measurable[mΩ, m] (fun ω : Ω ↦ ω) := by
      change m ≤ mΩ
      exact hm
    have hfst :
        (@Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω ↦ (ω, Y ω)) P).fst =
          P.trim hm := by
      ext s hs
      rw [Measure.fst_apply hs, Measure.map_apply (h_id.prodMk hY) (measurable_fst hs),
        ← Set.prod_univ, Set.mk_preimage_prod]
      rw [trim_measurableSet_eq hm hs]
      simp
    have hmap :
        @Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω ↦ (ω, Y ω)) P =
          P.trim hm ⊗ₘ κ := by
      rw [Measure.ext_prod_iff]
      intro s t hs ht
      have hreal :
          (@Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω ↦ (ω, Y ω)) P).real (s ×ˢ t) =
              (P.trim hm ⊗ₘ κ).real (s ×ˢ t) ↔
            @Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω ↦ (ω, Y ω)) P (s ×ˢ t) =
              (P.trim hm ⊗ₘ κ) (s ×ˢ t) :=
        measureReal_eq_measureReal_iff (measure_lt_top _ _).ne (measure_lt_top _ _).ne
      rw [← hreal]
      rw [measureReal_def, Measure.map_apply (h_id.prodMk hY) (hs.prod ht),
        Set.mk_preimage_prod, Set.inter_comm, measureReal_def, Measure.compProd_apply_prod hs ht]
      rw [← integral_toReal (κ.measurable_coe ht).aemeasurable]
      swap
      · exact Filter.Eventually.of_forall fun ω ↦ measure_lt_top (κ ω) t
      have hκ_trim : (fun ω ↦ (κ ω).real t) =ᵐ[P.trim hm] P⟦Y ⁻¹' t | m⟧ := by
        exact (((κ.measurable_coe ht).ennreal_toReal.stronglyMeasurable).ae_eq_trim_iff hm
          stronglyMeasurable_condExp).2 (hκ.ae_eq_conditionalProbability ht)
      change (P (Y ⁻¹' t ∩ (fun a ↦ a) ⁻¹' s)).toReal = ∫ a in s, (κ a).real t ∂P.trim hm
      rw [integral_congr_ae (ae_restrict_of_ae hκ_trim),
        ← setIntegral_trim hm stronglyMeasurable_condExp hs,
        setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator (hY ht)) hs,
        setIntegral_indicator (hY ht), integral_const, measureReal_restrict_apply_univ,
        smul_eq_mul, mul_one]
      simp [measureReal_def, Set.inter_comm]
    rw [hfst]
    exact hmap.symm

/-- For a finite measure `P`, if `κ` is a regular conditional distribution of `X` given the
sub-σ-algebra `m`, then the conditional expectation of `f ∘ X` given `m` agrees
`P`-almost everywhere with the integral of `f` against `κ`, provided the real-valued
`f` is measurable and `f ∘ X` is `P`-integrable. -/
theorem condExp_ae_eq_integral
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [mE : MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (m : MeasurableSpace Ω)
    (X : Ω → E) (κ : Kernel[m, mE] Ω E) (hκ : IsRegularCondDistrib P m X κ)
    {f : E → ℝ} (hf : Measurable f) (hf_int : Integrable (fun ω ↦ f (X ω)) P) :
    P[fun ω ↦ f (X ω) | m] =ᵐ[P] fun ω ↦ ∫ x, f x ∂κ ω := by
  let hm : m ≤ mΩ := hκ.le_ambient
  let ρ : @Measure (Ω × E) (m.prod mE) :=
    @Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω ↦ (ω, X ω)) P
  have h_id : Measurable[mΩ, m] (id : Ω → Ω) := measurable_id'' hm
  have h_pair : Measurable[mΩ, m.prod mE] (fun ω ↦ (ω, X ω)) :=
    h_id.prodMk hκ.measurable_Y
  -- Disintegrate the joint law of (id, X) over the trimmed base measure.
  have hρ_fst : ρ.fst = P.trim hm := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply h_pair (measurable_fst hs),
      ← Set.prod_univ, Set.mk_preimage_prod, trim_measurableSet_eq hm hs]
    simp
  have hρ : P.trim hm ⊗ₘ κ = ρ := by
    rw [← hρ_fst]
    exact @Measure.IsCondKernel.disintegrate Ω E m mE ρ κ
      (@instIsCondKernel Ω E mE mΩ P _ m X κ hκ)
  have hκ_sf : IsSFiniteKernel κ :=
    Kernel.IsFiniteKernel.isSFiniteKernel (h := IsZeroOrMarkovKernel.isFiniteKernel
      (h := IsMarkovKernel.IsZeroOrMarkovKernel (h := hκ.toIsMarkovKernel)))
  let g : Ω → ℝ := fun ω ↦ ∫ x, f x ∂κ ω
  have hg_meas : StronglyMeasurable[m] g := hf.stronglyMeasurable.integral_kernel
  have hf_snd : AEStronglyMeasurable (fun p : Ω × E ↦ f p.2) ρ :=
    (hf.comp measurable_snd).aestronglyMeasurable
  have hρ_int : Integrable (fun p : Ω × E ↦ f p.2) ρ :=
    (integrable_map_measure hf_snd h_pair.aemeasurable).2 hf_int
  have hcomp_int : Integrable (fun p : Ω × E ↦ f p.2) (P.trim hm ⊗ₘ κ) := by
    rw [hρ]
    exact hρ_int
  have hg_trim : Integrable g (P.trim hm) := by
    have hnorm := ((@Measure.integrable_compProd_iff Ω E m mE κ (P.trim hm)
      inferInstance hκ_sf ℝ inferInstance _ hcomp_int.aestronglyMeasurable).mp hcomp_int).2
    exact hnorm.mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ norm_integral_le_integral_norm (μ := κ ω) f)
  have hg : Integrable g P := integrable_of_integrable_trim hm hg_trim
  -- Verify the defining set-integral identity for conditional expectation.
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hg.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  intro s hs _
  calc
    ∫ ω in s, g ω ∂P = ∫ ω in s, g ω ∂P.trim hm := setIntegral_trim hm hg_meas hs
    _ = ∫ p in s ×ˢ Set.univ, f p.2 ∂(P.trim hm ⊗ₘ κ) := by
      symm
      simpa only [g, setIntegral_univ] using
        (@Measure.setIntegral_compProd Ω E m mE κ (P.trim hm) inferInstance hκ_sf
          ℝ inferInstance inferInstance s hs Set.univ MeasurableSet.univ _
          hcomp_int.integrableOn)
    _ = ∫ p in s ×ˢ Set.univ, f p.2 ∂ρ := by rw [hρ]
    _ = ∫ ω in (fun ω ↦ (ω, X ω)) ⁻¹' (s ×ˢ Set.univ), f (X ω) ∂P :=
      setIntegral_map (hs.prod MeasurableSet.univ) hf_snd h_pair.aemeasurable
    _ = ∫ ω in s, f (X ω) ∂P := by simp [Set.mk_preimage_prod]

end IsRegularCondDistrib

section CondDistrib

variable [mΩ : MeasurableSpace Ω]
variable {S : Type w} [mS : MeasurableSpace S] [StandardBorelSpace E] [Nonempty E]

/-- The canonical conditional distribution along `X` is a regular conditional distribution of `Y`
given the σ-algebra `σ(X) = mS.comap X`. -/
theorem isRegularCondDistrib_condDistrib
    (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → E} (hY : Measurable Y)
    {X : Ω → S} (hX : Measurable X) :
    IsRegularCondDistrib P (mS.comap X) Y
      ((condDistrib Y X P).comap X (Measurable.of_comap_le le_rfl)) := by
  refine
    { toIsMarkovKernel := inferInstance
      le_ambient := hX.comap_le
      measurable_Y := hY
      ae_eq_conditionalProbability := ?_ }
  intro B hB
  simpa using (condDistrib_ae_eq_condExp hX hY hB :
    (fun ω ↦ (condDistrib Y X P (X ω)).real B) =ᵐ[P] P⟦Y ⁻¹' B | mS.comap X⟧)

end CondDistrib

/-- For a finite measure `P`, a sub-σ-algebra `m` of the ambient σ-algebra, and a measurable map
`Y` into a standard Borel space, there exists a regular conditional distribution of `Y` given
`m`. The kernel is measurable with respect to `m` on its domain. -/
theorem exists_isRegularCondDistrib
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {Y : Ω → E} (hY : Measurable[mΩ, mE] Y) :
    ∃ κ : Kernel[m, mE] Ω E, IsRegularCondDistrib P m Y κ := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω⟩ := hΩ
    -- Local instance justification (proof-local temporary data): condDistrib and its laws require Nonempty E, supplied by Y ω in this branch.
    letI : Nonempty E := ⟨Y ω⟩
    have hX : Measurable[mΩ, m] (id : Ω → Ω) := measurable_id'' hm
    let κ : Kernel[m, mE] Ω E := condDistrib Y (id : Ω → Ω) P
    refine ⟨κ, { toIsMarkovKernel := inferInstance
                 le_ambient := hm
                 measurable_Y := hY
                 ae_eq_conditionalProbability := ?_ }⟩
    intro B hB
    simpa only [κ, id_eq, MeasurableSpace.comap_id] using
      (condDistrib_ae_eq_condExp (μ := P) hX hY hB)
  · have hEmpty : IsEmpty Ω := not_nonempty_iff.mp hΩ
    refine ⟨0, { toIsMarkovKernel := ⟨fun ω ↦ (hEmpty.false ω).elim⟩
                 le_ambient := hm
                 measurable_Y := hY
                 ae_eq_conditionalProbability := ?_ }⟩
    intro B hB
    exact Filter.EventuallyEq.of_eq (funext fun ω ↦ (hEmpty.false ω).elim)

/-- For a finite measure `P` on a standard Borel space `Ω` and a measurable observable `X`,
the real mass that `(condExpKernel P 𝒢).map X` assigns to a measurable set `s` agrees
`P`-almost everywhere with the conditional probability of `X ⁻¹' s` given the sub-σ-algebra `𝒢`. -/
theorem condExpKernel_map_ae_eq_condExp
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → E} (hX : Measurable[mΩ] X)
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {s : Set E} (hs : MeasurableSet s) :
    (fun ω ↦ (((condExpKernel (mΩ := mΩ) P 𝒢).map X) ω).real s) =ᵐ[P]
      P⟦X ⁻¹' s | 𝒢⟧ := by
  simpa only [measureReal_def, Kernel.map_apply' _ hX _ hs] using
    (condExpKernel_ae_eq_condExp (mΩ := mΩ) (μ := P) h𝒢 (hX hs))

/-- For a finite measure `P` on a standard Borel space `Ω`, mapping `condExpKernel P 𝒢`
along a measurable observable `X` gives a regular conditional distribution of `X` given
the sub-σ-algebra `𝒢`. -/
theorem isRegularCondDistrib_condExpKernel_map
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → E} (hX : Measurable[mΩ] X)
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) :
    IsRegularCondDistrib P 𝒢 X ((condExpKernel (mΩ := mΩ) P 𝒢).map X) where
  toIsMarkovKernel := Kernel.IsMarkovKernel.map (condExpKernel (mΩ := mΩ) P 𝒢) hX
  le_ambient := h𝒢
  measurable_Y := hX
  ae_eq_conditionalProbability := by
    intro B hB
    exact condExpKernel_map_ae_eq_condExp (mΩ := mΩ) P hX h𝒢 hB

end ProbabilityTheory
