/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.ConditionalExpectation.Lower
public import ReasLib.MeasureTheory.Function.ConditionalExpectation
import ReasLib.Analysis.Convex.SupportingLine
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Order.PartialSups
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Jensen inequality for lower conditional expectation

For an integrable real random variable taking values in an interval
almost surely, a convex function of its conditional expectation is
bounded above almost surely by the lower conditional expectation of the
convex transform, provided the transform has integrable negative part.
The inequality takes place in the extended reals.

Affine minorants give the bound at interior points by a countable
supporting-line argument. At an endpoint, the original random variable
agrees almost surely with the conditional expectation on the endpoint
event.
-/

public section

open Filter
open scoped MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]

/-- If `X` is integrable on a probability space and takes values almost surely in `I`,
an affine minorant of `φ` on `I`, evaluated at the conditional expectation of `X`, gives an
almost-sure lower bound for the lower conditional expectation of `φ ∘ X`. -/
lemma affine_condExp_le_lowerCondExp
    {ℱ : MeasurableSpace Ω} {I : Set ℝ} {X : Ω → ℝ} {φ : ℝ → ℝ} (hℱ : ℱ ≤ mΩ)
    (hX : Integrable X P) (hXI : ∀ᵐ ω ∂P, X ω ∈ I) {a b : ℝ}
    (hminor : ∀ x ∈ I, a * x + b ≤ φ x) :
    (fun ω ↦ ((a * P[X | ℱ] ω + b : ℝ) : EReal)) ≤ᵐ[P] lowerCondExp P ℱ (φ ∘ X) := by
  let g : Ω → ℝ := fun ω ↦ a * X ω + b
  -- Proof comment: an affine minorant composed with `X` stays integrable because `X` is.
  have hg_int : Integrable g P := by
    simpa [g] using (hX.const_mul a).add (integrable_const b)
  -- Proof comment: the pointwise affine lower bound transfers directly along the almost-sure
  -- interval membership of `X`.
  have hg_minor : g ≤ᵐ[P] φ ∘ X := by
    filter_upwards [hXI] with ω hω
    exact hminor (X ω) hω
  -- Proof comment: monotonicity of `lowerCondExp` moves the affine lower bound through
  -- conditional expectation.
  have hg_mono : lowerCondExp P ℱ g ≤ᵐ[P] lowerCondExp P ℱ (φ ∘ X) :=
    lowerCondExp_mono (mΩ := mΩ) hℱ hg_int.neg_part hg_minor
  have hcond_g : lowerCondExp P ℱ g =ᵐ[P] fun ω ↦ (P[g | ℱ] ω : EReal) :=
    lowerCondExp_ae_eq_condExp (mΩ := mΩ) hℱ hg_int
  -- Proof comment: for affine functions, ordinary conditional expectation is computed by
  -- linearity and the constant rule.
  have hlin : P[g | ℱ] =ᵐ[P] fun ω ↦ a * P[X | ℱ] ω + b := by
    calc
      P[g | ℱ] =ᵐ[P] a • P[X | ℱ] + P[fun _ : Ω ↦ b | ℱ] :=
        condExp_smul_add (mΩ := mΩ) a hX (integrable_const b)
      _ =ᵐ[P] fun ω ↦ a * P[X | ℱ] ω + b := by
        rw [condExp_const hℱ b]
        exact Filter.Eventually.of_forall fun ω ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcond_g' : lowerCondExp P ℱ g =ᵐ[P]
      fun ω ↦ ((a * P[X | ℱ] ω + b : ℝ) : EReal) := by
    filter_upwards [hcond_g, hlin] with ω hω₁ hω₂
    simpa [hω₂] using hω₁
  calc
    (fun ω ↦ ((a * P[X | ℱ] ω + b : ℝ) : EReal)) ≤ᵐ[P] lowerCondExp P ℱ g :=
      hcond_g'.symm.le
    _ ≤ᵐ[P] lowerCondExp P ℱ (φ ∘ X) := hg_mono

/-- On the event where the conditional expectation lies in `interior I`,
the countable interior supporting-line family yields the Jensen lower bound. -/
private lemma map_condExp_le_lowerCondExp_on_interior
    {ℱ : MeasurableSpace Ω} {I : Set ℝ} {X : Ω → ℝ} {φ : ℝ → ℝ} (hℱ : ℱ ≤ mΩ)
    (hX : Integrable X P) (hXI : ∀ᵐ ω ∂P, X ω ∈ I)
    {g : ℕ → interior I → ℝ} (hg : ∀ n, g n ∈ ConvexOn.interiorSupportingLines I φ)
    (hgSup : (⨆ n, g n) = Set.domRestrict (interior I) φ) :
    (fun ω ↦ (φ (P[X | ℱ] ω) : EReal)) ≤ᵐ[P.restrict {ω | P[X | ℱ] ω ∈ interior I}]
      lowerCondExp P ℱ (φ ∘ X) := by
  let Y : Ω → ℝ := P[X | ℱ]
  let B : Set Ω := {ω | Y ω ∈ interior I}
  have hBℱ : MeasurableSet[ℱ] B := by
    -- Proof comment: the interior event is measurable because conditional expectation is strongly
    -- measurable and `interior I` is open.
    have hY_meas : Measurable[ℱ] Y :=
      (stronglyMeasurable_condExp : StronglyMeasurable[ℱ] Y).measurable
    change MeasurableSet[ℱ] (Y ⁻¹' interior I)
    exact hY_meas isOpen_interior.measurableSet
  have hB : MeasurableSet[mΩ] B := hℱ _ hBℱ
  have h_lines :
      ∀ᵐ ω ∂P, ∀ n, ∀ hYωB : Y ω ∈ interior I,
        let xω : interior I := ⟨Y ω, hYωB⟩
        ((g n xω : ℝ) : EReal) ≤ lowerCondExp P ℱ (φ ∘ X) ω := by
    rw [ae_all_iff]
    intro n
    rcases hg n with ⟨q, a, hg_eq, hminor⟩
    have hminor_affine : ∀ x ∈ I, a * x + (φ q - a * q) ≤ φ x := by
      intro x hx
      have hx' := hminor x hx
      linarith
    have h_affine :
        (fun ω ↦ ((a * Y ω + (φ q - a * q) : ℝ) : EReal)) ≤ᵐ[P]
          lowerCondExp P ℱ (φ ∘ X) := by
      simpa [Y] using
        @affine_condExp_le_lowerCondExp Ω mΩ P _ ℱ I X φ
          hℱ hX hXI a (φ q - a * q) hminor_affine
    filter_upwards [h_affine] with ω hω hYωB
    let xω : interior I := ⟨Y ω, hYωB⟩
    have hrew : a * Y ω + (φ q - a * q) = φ q + a * ((xω : ℝ) - q) := by
      dsimp [xω]
      ring
    simpa [hg_eq, xω, hrew] using hω
  rw [Filter.EventuallyLE]
  change ∀ᵐ ω ∂P.restrict B, (φ (Y ω) : EReal) ≤ lowerCondExp P ℱ (φ ∘ X) ω
  have hae_le : ae (P.restrict B) ≤ ae P :=
    (Measure.absolutelyContinuous_restrict : P.restrict B ≪ P).ae_le
  have h_lines_restrict :
      ∀ᵐ ω ∂P.restrict B, ∀ n, ∀ hYωB : Y ω ∈ interior I,
        let xω : interior I := ⟨Y ω, hYωB⟩
        ((g n xω : ℝ) : EReal) ≤ lowerCondExp P ℱ (φ ∘ X) ω :=
    Filter.Eventually.filter_mono hae_le h_lines
  have h_memB : ∀ᵐ ω ∂P.restrict B, ω ∈ B := ae_restrict_mem hB
  filter_upwards [h_lines_restrict, h_memB] with ω hω_all hBω
  have hYωB : Y ω ∈ interior I := by
    simpa [B] using hBω
  let xω : interior I := ⟨Y ω, hYωB⟩
  have hgx_le : ∀ n, ((g n xω : ℝ) : EReal) ≤ lowerCondExp P ℱ (φ ∘ X) ω := by
    intro n
    simpa [xω] using hω_all n hYωB
  have hx_bdd : BddAbove (Set.range (fun n ↦ g n xω)) := by
    refine ⟨φ xω, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases hg n with ⟨q, a, hg_eq, hminor⟩
    simpa [hg_eq] using hminor xω (interior_subset xω.property)
  let f : ℕ → ℝ := fun n ↦ g n xω
  let fE : ℕ → EReal := fun n ↦ (f n : EReal)
  have hconv : Filter.Tendsto (fun n ↦ partialSups f n) Filter.atTop (nhds (φ xω)) := by
    have hxSup : (⨆ n, g n xω) = φ xω := by
      have hx := congrFun hgSup xω
      change (⨆ n, g n) xω = φ xω at hx
      simpa using hx
    have hlim :
        Filter.Tendsto (fun n ↦ partialSups f n) Filter.atTop (nhds (⨆ n, partialSups f n)) :=
      tendsto_atTop_ciSup (partialSups_monotone f) ((bddAbove_range_partialSups).2 hx_bdd)
    have hiSup_eq : (⨆ n, partialSups f n) = ⨆ n, f n := ciSup_partialSups_eq hx_bdd
    simpa [f, hiSup_eq, hxSup] using hlim
  have hconvE :
      Filter.Tendsto (fun n ↦ ((partialSups f n : ℝ) : EReal)) Filter.atTop
        (nhds (φ xω : EReal)) :=
    EReal.tendsto_coe.2 hconv
  have hconst :
      Filter.Tendsto (fun _ : ℕ ↦ lowerCondExp P ℱ (φ ∘ X) ω) Filter.atTop
        (nhds (lowerCondExp P ℱ (φ ∘ X) ω)) := tendsto_const_nhds
  have hpartialSups_coe :
      ∀ n, ((partialSups f n : ℝ) : EReal) = partialSups fE n := by
    have hcoe_mono : Monotone (fun x : ℝ ↦ (x : EReal)) := EReal.coe_strictMono.monotone
    intro n
    induction n with
    | zero =>
        simp [f, fE, partialSups_zero]
    | succ n ihn =>
        have hsucc_f : partialSups f (n + 1) = partialSups f n ⊔ f (n + 1) := by
          simpa only [Order.succ_eq_add_one] using partialSups_succ f n
        have hsucc_fE : partialSups fE (n + 1) = partialSups fE n ⊔ fE (n + 1) := by
          simpa only [Order.succ_eq_add_one] using partialSups_succ fE n
        rw [hsucc_f, hsucc_fE]
        simpa [fE, ihn] using hcoe_mono.map_sup (partialSups f n) (f (n + 1))
  have hpartial_le :
      ∀ n, ((partialSups f n : ℝ) : EReal) ≤ lowerCondExp P ℱ (φ ∘ X) ω := by
    intro n
    rw [hpartialSups_coe n]
    exact partialSups_le fE n _ fun j _ ↦ by simpa [f, fE] using hgx_le j
  have hlimit_le := le_of_tendsto_of_tendsto' hconvE hconst hpartial_le
  simpa [Y, xω] using hlimit_le

/-- On the event where the conditional expectation hits a frontier point
of the interval, the lower conditional expectation of `φ ∘ X` dominates the corresponding boundary
value `φ c`. -/
private lemma endpoint_value_le_lowerCondExp_on_condExp_eq
    {ℱ : MeasurableSpace Ω} {I : Set ℝ} {X : Ω → ℝ} {φ : ℝ → ℝ} (hℱ : ℱ ≤ mΩ)
    (hX : Integrable X P) (hXI : ∀ᵐ ω ∂P, X ω ∈ I)
    (hφXneg : Integrable (fun ω ↦ (φ (X ω))⁻) P) (hI : Set.OrdConnected I)
    {c : ℝ} (hc : c ∈ frontier I) :
    (fun _ ↦ (φ c : EReal)) ≤ᵐ[P.restrict {ω | P[X | ℱ] ω = c}]
      lowerCondExp P ℱ (φ ∘ X) := by
  let Y : Ω → ℝ := P[X | ℱ]
  let A : Set Ω := {ω | Y ω = c}
  have hY_meas : Measurable[ℱ] Y :=
    (stronglyMeasurable_condExp : StronglyMeasurable[ℱ] Y).measurable
  have hAℱ : MeasurableSet[ℱ] A := by
    change MeasurableSet[ℱ] (Y ⁻¹' {c})
    exact hY_meas isClosed_singleton.measurableSet
  have hA : MeasurableSet[mΩ] A := hℱ _ hAℱ
  have hXeq : X =ᵐ[P.restrict A] fun _ ↦ c :=
    ae_eq_const_on_condExp_eq_of_mem_frontier (mΩ := mΩ) hℱ hX hXI hI hc
  let g : Ω → ℝ :=
    A.indicator (fun _ ↦ φ c) + Aᶜ.indicator (fun ω ↦ -((φ (X ω))⁻))
  have hg_int : Integrable g P := by
    -- Proof comment: `g` is the sum of an indicator of a constant and the localized negative part
    -- of `φ ∘ X`, so both pieces are integrable.
    refine ((integrable_const (φ c)).indicator hA).add ?_
    exact hφXneg.neg.indicator hA.compl
  have hφ_restrict :
      (fun ω ↦ φ (X ω)) =ᵐ[P.restrict A] fun _ ↦ φ c := by
    filter_upwards [hXeq] with ω hω
    simp [hω]
  have hφ_on_A :
      A.indicator (fun ω ↦ φ (X ω)) =ᵐ[P] A.indicator (fun _ ↦ φ c) := by
    change ∀ᵐ ω ∂P.restrict A, φ (X ω) = φ c at hφ_restrict
    rw [ae_restrict_iff' hA] at hφ_restrict
    filter_upwards [hφ_restrict] with ω hω
    by_cases hωA : ω ∈ A
    · simp [hωA, hω hωA]
    · simp [hωA]
  have hg_le : g ≤ᵐ[P] φ ∘ X := by
    -- Proof comment: on `A` the function `g` agrees with the boundary value `φ c = φ (X)`, and
    -- off `A` it is the negative part lower bound `-(φ(X))⁻ ≤ φ(X)`.
    filter_upwards [hφ_on_A] with ω hω
    have hcompl_le :
        Aᶜ.indicator (fun ω ↦ -((φ (X ω))⁻)) ω ≤ Aᶜ.indicator (φ ∘ X) ω := by
      by_cases hωA : ω ∈ A
      · simp [hωA]
      · simp [hωA]
        by_cases hφω : 0 ≤ φ (X ω)
        · rw [negPart_eq_zero.2 hφω]
          linarith
        · rw [negPart_eq_neg.2 (le_of_not_ge hφω)]
          linarith
    calc
      g ω
          = A.indicator (fun _ ↦ φ c) ω + Aᶜ.indicator (fun ω ↦ -((φ (X ω))⁻)) ω := rfl
      _ ≤ A.indicator (φ ∘ X) ω + Aᶜ.indicator (φ ∘ X) ω := by
            exact add_le_add (le_of_eq hω.symm) hcompl_le
      _ = φ (X ω) := by
            by_cases hωA : ω ∈ A
            · simp [hωA]
            · simp [hωA]
  have hmono :
      lowerCondExp P ℱ g ≤ᵐ[P] lowerCondExp P ℱ (φ ∘ X) :=
    lowerCondExp_mono (mΩ := mΩ) hℱ hg_int.neg_part hg_le
  have h_on_A : A.indicator g = A.indicator (fun _ ↦ φ c) := by
    funext ω
    by_cases hωA : ω ∈ A
    · simp [g, hωA]
    · simp [g, hωA]
  have hPg_indicator :
      A.indicator (P[g | ℱ]) =ᵐ[P] A.indicator (fun _ ↦ φ c) := by
    -- Proof comment: restricting `g` to the endpoint event removes the off-event term, so the
    -- conditional expectation of that restriction is the same constant on `A`.
    calc
      A.indicator (P[g | ℱ]) =ᵐ[P] P[A.indicator g | ℱ] := by
        exact (condExp_indicator hg_int hAℱ).symm
      _ = P[A.indicator (fun _ ↦ φ c) | ℱ] := by rw [h_on_A]
      _ =ᵐ[P] A.indicator (P[fun _ : Ω ↦ φ c | ℱ]) :=
        condExp_indicator (integrable_const (φ c)) hAℱ
      _ =ᵐ[P] A.indicator (fun _ ↦ φ c) := by
        simp [condExp_const hℱ (φ c)]
  have hPg_eq :
      P[g | ℱ] =ᵐ[P.restrict A] fun _ ↦ φ c := by
    change ∀ᵐ ω ∂P.restrict A, P[g | ℱ] ω = φ c
    rw [ae_restrict_iff' hA]
    rw [Filter.EventuallyEq] at hPg_indicator
    filter_upwards [hPg_indicator] with ω hω hωA
    simpa [hωA] using hω
  have hae_le : ae (P.restrict A) ≤ ae P :=
    (Measure.absolutelyContinuous_restrict : P.restrict A ≪ P).ae_le
  have hlow_g :
      lowerCondExp P ℱ g =ᵐ[P.restrict A] fun _ ↦ (φ c : EReal) := by
    have hlow :
        lowerCondExp P ℱ g =ᵐ[P] fun ω ↦ (P[g | ℱ] ω : EReal) :=
      lowerCondExp_ae_eq_condExp (mΩ := mΩ) hℱ hg_int
    have hlowA :
        lowerCondExp P ℱ g =ᵐ[P.restrict A] fun ω ↦ (P[g | ℱ] ω : EReal) :=
      Filter.Eventually.filter_mono hae_le hlow
    have hPg_eqE :
        (fun ω ↦ (P[g | ℱ] ω : EReal)) =ᵐ[P.restrict A] fun _ ↦ (φ c : EReal) := by
      filter_upwards [hPg_eq] with ω hω
      simp [hω]
    exact hlowA.trans hPg_eqE
  have hmonoA :
      lowerCondExp P ℱ g ≤ᵐ[P.restrict A] lowerCondExp P ℱ (φ ∘ X) :=
    Filter.Eventually.filter_mono hae_le hmono
  calc
    (fun _ ↦ (φ c : EReal)) ≤ᵐ[P.restrict A] lowerCondExp P ℱ g := hlow_g.symm.le
    _ ≤ᵐ[P.restrict A] lowerCondExp P ℱ (φ ∘ X) := hmonoA

/-- On the endpoint event `{P[X | ℱ] = c}`, the Jensen lower bound can
be rewritten directly in terms of `φ (P[X | ℱ])`. -/
private lemma map_condExp_le_lowerCondExp_on_endpoint
    {ℱ : MeasurableSpace Ω} {I : Set ℝ} {X : Ω → ℝ} {φ : ℝ → ℝ} (hℱ : ℱ ≤ mΩ)
    (hX : Integrable X P) (hXI : ∀ᵐ ω ∂P, X ω ∈ I)
    (hφXneg : Integrable (fun ω ↦ (φ (X ω))⁻) P) (hI : Set.OrdConnected I)
    {c : ℝ} (hc : c ∈ frontier I) :
    (fun ω ↦ (φ (P[X | ℱ] ω) : EReal)) ≤ᵐ[P.restrict {ω | P[X | ℱ] ω = c}]
      lowerCondExp P ℱ (φ ∘ X) := by
  let Y : Ω → ℝ := P[X | ℱ]
  let A : Set Ω := {ω | Y ω = c}
  have hY_meas : Measurable[ℱ] Y :=
    (stronglyMeasurable_condExp : StronglyMeasurable[ℱ] Y).measurable
  have hAℱ : MeasurableSet[ℱ] A := by
    change MeasurableSet[ℱ] (Y ⁻¹' {c})
    exact hY_meas isClosed_singleton.measurableSet
  have hA : MeasurableSet[mΩ] A := hℱ _ hAℱ
  have hconst :
      (fun _ ↦ (φ c : EReal)) ≤ᵐ[P.restrict A] lowerCondExp P ℱ (φ ∘ X) :=
    @endpoint_value_le_lowerCondExp_on_condExp_eq Ω mΩ P _ ℱ I X φ
      hℱ hX hXI hφXneg hI c hc
  have hY_eq :
      (fun ω ↦ (φ (Y ω) : EReal)) =ᵐ[P.restrict A] fun _ ↦ (φ c : EReal) := by
    change ∀ᵐ ω ∂P.restrict A, (φ (Y ω) : EReal) = (φ c : EReal)
    rw [ae_restrict_iff' hA]
    exact Filter.Eventually.of_forall fun ω hω ↦ by
      have hYω : Y ω = c := by simpa [A] using hω
      simp [hYω]
  exact hY_eq.le.trans hconst

/-- Conditional Jensen's inequality for the lower conditional expectation. If `X` is
integrable on a probability space and takes values almost surely in `I`, `φ` is convex on
`I`, and the negative part of `φ ∘ X` is integrable, then `φ (P[X | ℱ])`, coerced to
`EReal`, is almost surely at most the lower conditional expectation of `φ ∘ X`. -/
theorem map_condExp_le_lowerCondExp
    {ℱ : MeasurableSpace Ω} {I : Set ℝ} {X : Ω → ℝ} {φ : ℝ → ℝ} (hℱ : ℱ ≤ mΩ)
    (hX : Integrable X P) (hXI : ∀ᵐ ω ∂P, X ω ∈ I) (hφ : ConvexOn ℝ I φ)
    (hφXneg : Integrable (fun ω ↦ (φ (X ω))⁻) P) :
    (fun ω ↦ (φ (P[X | ℱ] ω) : EReal)) ≤ᵐ[P] lowerCondExp P ℱ (φ ∘ X) := by
  let Y : Ω → ℝ := P[X | ℱ]
  let lhs : Ω → EReal := fun ω ↦ (φ (Y ω) : EReal)
  let rhs : Ω → EReal := lowerCondExp P ℱ (φ ∘ X)
  have hI : Set.OrdConnected I := hφ.1.ordConnected
  -- Proof comment: the first stable step is to place the conditional expectation back in the same
  -- interval as `X`.
  have hYI : ∀ᵐ ω ∂P, Y ω ∈ I :=
    MeasureTheory.condExp_mem_interval_ae (mΩ := mΩ) hℱ hI hX hXI
  let B : Set Ω := {ω | Y ω ∈ interior I}
  have h_interior :
      lhs ≤ᵐ[P.restrict B] rhs := by
    by_cases hJ : Nonempty (interior I)
    · obtain ⟨g, hg, hgSup⟩ := hφ.exists_seq_interiorSupportingLines hJ
      exact @map_condExp_le_lowerCondExp_on_interior Ω mΩ P _ ℱ I X φ
        hℱ hX hXI g hg hgSup
    · have hB_empty : B = ∅ := by
        ext ω
        constructor
        · intro hω
          have hYω : Y ω ∈ interior I := by simpa [B] using hω
          exact (hJ ⟨⟨Y ω, hYω⟩⟩).elim
        · intro hω
          exact False.elim hω
      simp [hB_empty, Filter.EventuallyLE]
  have hY_meas : Measurable[ℱ] Y :=
    (stronglyMeasurable_condExp : StronglyMeasurable[ℱ] Y).measurable
  have hBℱ : MeasurableSet[ℱ] B := by
    change MeasurableSet[ℱ] (Y ⁻¹' interior I)
    exact hY_meas isOpen_interior.measurableSet
  have hB : MeasurableSet[mΩ] B := hℱ _ hBℱ
  have h_interior_imp : ∀ᵐ ω ∂P, Y ω ∈ interior I → lhs ω ≤ rhs ω := by
    -- Proof comment: rewrite the restricted interior estimate as a global implication on the
    -- interior event.
    change ∀ᵐ ω ∂P.restrict B, lhs ω ≤ rhs ω at h_interior
    rw [ae_restrict_iff' hB] at h_interior
    simpa [B, lhs, rhs, Filter.EventuallyLE] using h_interior
  have h_endpoint_imp :
      ∀ {c : ℝ}, c ∈ frontier I →
        ∀ᵐ ω ∂P, Y ω = c → lhs ω ≤ rhs ω := by
    intro c hc
    let A : Set Ω := {ω | Y ω = c}
    have hAℱ : MeasurableSet[ℱ] A := by
      change MeasurableSet[ℱ] (Y ⁻¹' {c})
      exact hY_meas isClosed_singleton.measurableSet
    have hA : MeasurableSet[mΩ] A := hℱ _ hAℱ
    have hAevent :
        lhs ≤ᵐ[P.restrict A] rhs :=
      @map_condExp_le_lowerCondExp_on_endpoint Ω mΩ P _ ℱ I X φ hℱ hX hXI hφXneg hI c hc
    change ∀ᵐ ω ∂P.restrict A, lhs ω ≤ rhs ω at hAevent
    rw [ae_restrict_iff' hA] at hAevent
    simpa [A, lhs, rhs, Y, Filter.EventuallyLE] using hAevent
  -- Proof comment: classify the interval shape and splice the interior estimate with the
  -- endpoint-event estimate(s) furnished by the boundary localization lemma.
  rcases hI.isPreconnected.mem_intervals with hIcc | hIco | hIoc | hIoo | hIci | hIoi | hIic |
      hIio | hIuniv | hIempty
  · let a : ℝ := sInf I
    let b : ℝ := sSup I
    have hab : a ≤ b := by
      by_contra hab
      have : ∀ᵐ ω ∂P, False := by
        filter_upwards [hYI] with ω hω
        have hy : Y ω ∈ Set.Icc a b := by
          rw [hIcc] at hω
          simpa [a, b] using hω
        exact (not_le_of_gt (lt_of_not_ge hab)) (hy.1.trans hy.2)
      have hbot : ae P = ⊥ := Filter.eventually_false_iff_eq_bot.mp this
      exact IsProbabilityMeasure.ae_neBot.ne hbot
    have ha_frontier : a ∈ frontier I := by
      rw [hIcc, frontier_Icc hab]
      simp [a, b]
    have hb_frontier : b ∈ frontier I := by
      rw [hIcc, frontier_Icc hab]
      simp [a, b]
    have hleft := h_endpoint_imp ha_frontier
    have hright := h_endpoint_imp hb_frontier
    filter_upwards [hYI, h_interior_imp, hleft, hright] with ω hω hωint hωa hωb
    have hy : Y ω ∈ Set.Icc a b := by
      rw [hIcc] at hω
      simpa [a, b] using hω
    by_cases hya : Y ω = a
    · exact hωa hya
    · by_cases hyb : Y ω = b
      · exact hωb hyb
      · exact hωint (by
          have ha_lt : a < Y ω := lt_of_le_of_ne hy.1 (by intro hEq; exact hya hEq.symm)
          have hy_lt_b : Y ω < b := lt_of_le_of_ne hy.2 hyb
          rw [hIcc, interior_Icc]
          simpa [a, b] using ⟨ha_lt, hy_lt_b⟩)
  · let a : ℝ := sInf I
    let b : ℝ := sSup I
    by_cases hab : a < b
    · have ha_frontier : a ∈ frontier I := by
        rw [hIco, frontier_Ico hab]
        simp [a, b]
      have hleft := h_endpoint_imp ha_frontier
      filter_upwards [hYI, h_interior_imp, hleft] with ω hω hωint hωa
      have hy : Y ω ∈ Set.Ico a b := by
        rw [hIco] at hω
        simpa [a, b] using hω
      by_cases hya : Y ω = a
      · exact hωa hya
      · exact hωint (by
          have ha_lt : a < Y ω := lt_of_le_of_ne hy.1 (by intro hEq; exact hya hEq.symm)
          rw [hIco, interior_Ico]
          simpa [a, b] using ⟨ha_lt, hy.2⟩)
    · filter_upwards [hYI] with ω hω
      have hy : Y ω ∈ Set.Ico a b := by
        rw [hIco] at hω
        simpa [a, b] using hω
      exact (hab (lt_of_le_of_lt hy.1 hy.2)).elim
  · let a : ℝ := sInf I
    let b : ℝ := sSup I
    by_cases hab : a < b
    · have hb_frontier : b ∈ frontier I := by
        rw [hIoc, frontier_Ioc hab]
        simp [a, b]
      have hright := h_endpoint_imp hb_frontier
      filter_upwards [hYI, h_interior_imp, hright] with ω hω hωint hωb
      have hy : Y ω ∈ Set.Ioc a b := by
        rw [hIoc] at hω
        simpa [a, b] using hω
      by_cases hyb : Y ω = b
      · exact hωb hyb
      · exact hωint (by
          have hy_lt_b : Y ω < b := lt_of_le_of_ne hy.2 hyb
          rw [hIoc, interior_Ioc]
          simpa [a, b] using ⟨hy.1, hy_lt_b⟩)
    · filter_upwards [hYI] with ω hω
      have hy : Y ω ∈ Set.Ioc a b := by
        rw [hIoc] at hω
        simpa [a, b] using hω
      exact (hab (lt_of_lt_of_le hy.1 hy.2)).elim
  · let a : ℝ := sInf I
    let b : ℝ := sSup I
    by_cases hab : a < b
    · filter_upwards [hYI, h_interior_imp] with ω hω hωint
      have hy : Y ω ∈ Set.Ioo a b := by
        rw [hIoo] at hω
        simpa [a, b] using hω
      exact hωint (by
        rw [hIoo, interior_Ioo]
        simpa [a, b] using hy)
    · filter_upwards [hYI] with ω hω
      have hy : Y ω ∈ Set.Ioo a b := by
        rw [hIoo] at hω
        simpa [a, b] using hω
      exact (hab (lt_trans hy.1 hy.2)).elim
  · let a : ℝ := sInf I
    have ha_frontier : a ∈ frontier I := by
      rw [hIci, frontier_Ici]
      simp [a]
    have hleft := h_endpoint_imp ha_frontier
    filter_upwards [hYI, h_interior_imp, hleft] with ω hω hωint hωa
    have hy : Y ω ∈ Set.Ici a := by
      rw [hIci] at hω
      simpa [a] using hω
    by_cases hya : Y ω = a
    · exact hωa hya
    · exact hωint (by
        have ha_lt : a < Y ω := lt_of_le_of_ne hy (by intro hEq; exact hya hEq.symm)
        rw [hIci, interior_Ici]
        simpa [a] using ha_lt)
  · filter_upwards [hYI, h_interior_imp] with ω hω hωint
    have hy : Y ω ∈ Set.Ioi (sInf I) := by
      rw [hIoi] at hω
      simpa using hω
    exact hωint (by
      rw [hIoi, interior_Ioi]
      simpa using hy)
  · let a : ℝ := sSup I
    have ha_frontier : a ∈ frontier I := by
      rw [hIic, frontier_Iic]
      simp [a]
    have hright := h_endpoint_imp ha_frontier
    filter_upwards [hYI, h_interior_imp, hright] with ω hω hωint hωa
    have hy : Y ω ∈ Set.Iic a := by
      rw [hIic] at hω
      simpa [a] using hω
    by_cases hya : Y ω = a
    · exact hωa hya
    · exact hωint (by
        have hy_lt_a : Y ω < a := lt_of_le_of_ne hy hya
        rw [hIic, interior_Iic]
        simpa [a] using hy_lt_a)
  · filter_upwards [hYI, h_interior_imp] with ω hω hωint
    have hy : Y ω ∈ Set.Iio (sSup I) := by
      rw [hIio] at hω
      simpa using hω
    exact hωint (by
      rw [hIio, interior_Iio]
      simpa using hy)
  · filter_upwards [h_interior_imp] with ω hωint
    simpa [hIuniv] using hωint (by simp [hIuniv])
  · filter_upwards [hYI] with ω hω
    exfalso
    rw [hIempty] at hω
    simp at hω

end MeasureTheory
