/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Tactic.Linarith

/-!
# Lower conditional expectation

The extended-real function `lowerCondExp` subtracts the conditional
Lebesgue expectation of the negative part from that of the positive
part. On a probability space an integrable negative part ensures that
the result lies in `(-∞, ∞]` almost surely.

The lower conditional expectation is monotone and agrees almost surely
with ordinary conditional expectation on integrable functions. It is
also the almost-sure limit along increasing integrable approximations
bounded below by the negative of the limit function's negative part.
-/

public section

open Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {P : Measure[mΩ] Ω}

/-- An admissible increasing integrable approximation of `X` is an increasing sequence of
integrable functions bounded below by `-X⁻` that converges pointwise to `X`. -/
@[expose] def IsIncreasingIntegrableApprox {m : MeasurableSpace Ω} (P : Measure[m] Ω)
    (X : Ω → ℝ) (Xn : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Integrable (Xn n) P) ∧
    (∀ n ω, -(X ω)⁻ ≤ Xn n ω) ∧
    Monotone Xn ∧
    ∀ ω, Tendsto (fun n ↦ Xn n ω) atTop (nhds (X ω))

/-- The lower-integrable conditional expectation is the canonical `EReal`-valued extension of
`P[X | ℱ]`, obtained from the conditional Lebesgue expectations of the positive and negative
parts. For `X⁻ ∈ L¹(P)`, it takes values in `(-∞, ∞]` almost surely. -/
@[expose] noncomputable def lowerCondExp {m : MeasurableSpace Ω} (P : Measure[m] Ω)
    (ℱ : MeasurableSpace Ω) (X : Ω → ℝ) : Ω → EReal :=
  fun ω ↦ (P⁻[fun ω ↦ ENNReal.ofReal (X ω) | ℱ] ω : EReal) -
    P⁻[fun ω ↦ ENNReal.ofReal (-X ω) | ℱ] ω

section Probability

variable [hP : IsProbabilityMeasure P] {ℱ : MeasurableSpace Ω}

include hP

/-- For a nonnegative integrable real-valued random variable, the
`EReal` coercion of the usual conditional expectation agrees almost surely with the conditional
Lebesgue expectation. -/
lemma ae_coe_condExp_eq_condLExp_of_nonneg
    {Y : Ω → ℝ} (hY_nonneg : 0 ≤ᵐ[P] Y) (hY : Integrable Y P) :
    (fun ω ↦ ((P[Y | ℱ] ω : ℝ) : EReal)) =ᵐ[P]
      fun ω ↦ (P⁻[fun ω ↦ ENNReal.ofReal (Y ω) | ℱ] ω : EReal) := by
  have hcond_nonneg : 0 ≤ᵐ[P] P[Y | ℱ] := condExp_nonneg hY_nonneg
  filter_upwards [condLExp_ofReal ℱ hY hY_nonneg, hcond_nonneg] with ω hω hω_nonneg
  change (P[Y | ℱ] ω : EReal) = (P⁻[fun ω ↦ ENNReal.ofReal (Y ω) | ℱ] ω : EReal)
  change 0 ≤ P[Y | ℱ] ω at hω_nonneg
  rw [hω, EReal.coe_ennreal_ofReal, max_eq_left hω_nonneg]

/-- The lower conditional expectation is almost surely the conditional Lebesgue expectation of
the positive part minus that of the negative part, with subtraction in `EReal`. -/
lemma lowerCondExp_posPartNegPart_ae {X : Ω → ℝ} :
    lowerCondExp P ℱ X =ᵐ[P] fun ω ↦
      (P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : EReal) -
        P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁻) | ℱ] ω := by
  have hpos : (fun ω ↦ ENNReal.ofReal (X ω)) = fun ω ↦ ENNReal.ofReal ((X ω)⁺) :=
    funext fun ω ↦ by simp [posPart]
  have hneg : (fun ω ↦ ENNReal.ofReal (-X ω)) = fun ω ↦ ENNReal.ofReal ((X ω)⁻) :=
    funext fun ω ↦ by simp [negPart]
  unfold lowerCondExp
  rw [hpos, hneg]

-- Proof sketch: `P⁻[fun ω ↦ ENNReal.ofReal (-X ω) | ℱ]` is finite almost surely when `X⁻` is
-- integrable, so the difference defining `lowerCondExp P ℱ X` cannot be `⊥` except on a
-- `P`-null set.
/-- If `X⁻` is integrable, then the lower conditional expectation takes values in `(-∞, ∞]`
almost surely. -/
theorem lowerCondExp_ne_bot_ae (hℱ : ℱ ≤ mΩ)
    {X : Ω → ℝ} (hXneg : Integrable (fun ω ↦ (X ω)⁻) P) :
    ∀ᵐ ω ∂P, lowerCondExp P ℱ X ω ≠ ⊥ := by
  have hnonneg : 0 ≤ᵐ[P] (fun ω ↦ (X ω)⁻) :=
    Eventually.of_forall fun ω ↦ negPart_nonneg (X ω)
  have hlintegral : ∫⁻ ω, ENNReal.ofReal ((X ω)⁻) ∂P ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hXneg.aestronglyMeasurable hnonneg).2 hXneg
  have hfinite : ∀ᵐ ω ∂P, P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁻) | ℱ] ω ≠ ⊤ :=
    condLExp_ne_top hlintegral
  filter_upwards [hfinite, lowerCondExp_posPartNegPart_ae
    (mΩ := mΩ) (P := P) (ℱ := ℱ) (X := X)] with ω hω_fin hω_parts
  rw [hω_parts, sub_eq_add_neg]
  intro hbot
  rcases EReal.add_eq_bot_iff.mp hbot with hpos | hneg
  · exact EReal.coe_ennreal_ne_bot _ hpos
  · exact hω_fin (EReal.coe_ennreal_eq_top_iff.mp (EReal.neg_eq_bot_iff.mp hneg))

/-- The conditional Lebesgue expectations of an increasing sequence
converging pointwise identify the almost-sure `iSup` candidate with the conditional Lebesgue
expectation of the limit. -/
private lemma ae_eq_iSup_condLExp_of_nonneg_monotone_limit
    (hℱ : ℱ ≤ mΩ) {Yn : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hYn : ∀ n, Integrable (Yn n) P) (_hnonneg : ∀ n, 0 ≤ᵐ[P] Yn n) (hmono : Monotone Yn)
    (hlim : ∀ ω, Tendsto (fun n ↦ Yn n ω) atTop (nhds (Y ω))) :
    (fun ω ↦ ⨆ n, P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω) =ᵐ[P]
      fun ω ↦ P⁻[fun ω ↦ ENNReal.ofReal (Y ω) | ℱ] ω := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Yn n ω)
  have hf_mono (ω : Ω) : Monotone fun n ↦ f n ω :=
    fun _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hmono hmn ω)
  have hf_iSup : (fun ω ↦ ⨆ n, f n ω) =ᵐ[P] fun ω ↦ ENNReal.ofReal (Y ω) :=
    Eventually.of_forall fun ω ↦ iSup_eq_of_tendsto (hf_mono ω) (ENNReal.tendsto_ofReal (hlim ω))
  exact (iSup_condLExp_ae_eq hℱ
    (fun n ↦ (hYn n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (Eventually.of_forall hf_mono)).trans (condLExp_congr_ae hf_iSup)

/-- The conditioned nonnegative sequence converges almost surely to the
conditional Lebesgue expectation of the pointwise limit. -/
private lemma ae_tendsto_condLExp_of_nonneg_monotone_limit
    (hℱ : ℱ ≤ mΩ) {Yn : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hYn : ∀ n, Integrable (Yn n) P) (hnonneg : ∀ n, 0 ≤ᵐ[P] Yn n) (hmono : Monotone Yn)
    (hlim : ∀ ω, Tendsto (fun n ↦ Yn n ω) atTop (nhds (Y ω))) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω) atTop
        (nhds (P⁻[fun ω ↦ ENNReal.ofReal (Y ω) | ℱ] ω)) := by
  have hiSup_eq :=
    ae_eq_iSup_condLExp_of_nonneg_monotone_limit (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hYn hnonneg
      hmono hlim
  have hmono_cond :
      ∀ᵐ ω ∂P,
        Monotone fun n ↦ P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω := by
    -- Proof comment: the conditional expectations are monotone almost surely because each
    -- pair `(m,n)` inherits the pointwise order of the source sequence.
    change ∀ᵐ ω ∂P, ∀ m n, m ≤ n →
      P⁻[fun ω ↦ ENNReal.ofReal (Yn m ω) | ℱ] ω ≤
        P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω
    rw [MeasureTheory.ae_all_iff]
    intro m
    rw [MeasureTheory.ae_all_iff]
    intro n
    by_cases hmn : m ≤ n
    · filter_upwards
        [MeasureTheory.condLExp_mono <|
          Filter.Eventually.of_forall fun ω ↦ ENNReal.ofReal_le_ofReal (hmono hmn ω)]
        with ω hω _ using hω
    · exact MeasureTheory.ae_of_all _ fun ω hω ↦ False.elim (hmn hω)
  filter_upwards [hiSup_eq, hmono_cond] with ω hω_eq hω_mono
  -- Proof comment: once the almost-sure `iSup` is identified with the limit, monotone
  -- convergence in the order topology gives the desired pointwise `Tendsto`.
  simpa [hω_eq] using (tendsto_atTop_iSup hω_mono)

/-- Coercing the monotone `condLExp` convergence from `ℝ≥0∞` to
`EReal` preserves the almost-sure limit. -/
private lemma ae_tendsto_coe_condLExp_of_nonneg_monotone_limit
    (hℱ : ℱ ≤ mΩ) {Yn : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hYn : ∀ n, Integrable (Yn n) P) (hnonneg : ∀ n, 0 ≤ᵐ[P] Yn n) (hmono : Monotone Yn)
    (hlim : ∀ ω, Tendsto (fun n ↦ Yn n ω) atTop (nhds (Y ω))) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal)) atTop
        (nhds ((P⁻[fun ω ↦ ENNReal.ofReal (Y ω) | ℱ] ω : ENNReal) : EReal)) := by
  -- Proof comment: the coercion `ENNReal → EReal` is continuous, so it preserves the limit.
  exact
    (ae_tendsto_condLExp_of_nonneg_monotone_limit (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hYn hnonneg
      hmono hlim).mono fun ω hω ↦
        (continuous_coe_ennreal_ereal.tendsto _).comp hω

/-- After shifting by `X⁻`, the signed conditional expectation of `Xn`
is almost surely the nonnegative conditional-Lebesgue expectation of the shifted sequence minus
the fixed `X⁻` correction. -/
private lemma shiftedCondExpSubCorrection_ae
    {X : Ω → ℝ} (hXneg : Integrable (fun ω ↦ (X ω)⁻) P) {Xn : ℕ → Ω → ℝ}
    (hXn : IsIncreasingIntegrableApprox P X Xn) :
    let Yn : ℕ → Ω → ℝ := fun n ω ↦ Xn n ω + (X ω)⁻
    ∀ᵐ ω ∂P, ∀ n,
      ((P[Xn n | ℱ] ω : ℝ) : EReal) =
        (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal) -
          ((P[fun ω ↦ (X ω)⁻ | ℱ] ω : ℝ) : EReal) := by
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ Xn n ω + (X ω)⁻
  have hYn_int : ∀ n, Integrable (Yn n) P := fun n ↦ (hXn.1 n).add hXneg
  have hYn_nonneg : ∀ n, 0 ≤ᵐ[P] Yn n := by
    -- Proof comment: the admissibility lower bound becomes nonnegativity after shifting by `X⁻`.
    intro n
    filter_upwards with ω
    have hω := hXn.2.1 n ω
    dsimp [Yn]
    linarith
  have hYn_cond :
      ∀ᵐ ω ∂P, ∀ n,
        ((P[Yn n | ℱ] ω : ℝ) : EReal) =
          (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal) := by
    -- Proof comment: each shifted term is nonnegative, so its real-valued `condExp` matches
    -- the native nonnegative `condLExp`.
    rw [MeasureTheory.ae_all_iff]
    intro n
    exact @ae_coe_condExp_eq_condLExp_of_nonneg Ω mΩ P _ ℱ (Yn n) (hYn_nonneg n) (hYn_int n)
  have hshift_add :
      ∀ᵐ ω ∂P, ∀ n,
        P[Yn n | ℱ] ω = P[Xn n | ℱ] ω + P[fun ω ↦ (X ω)⁻ | ℱ] ω := by
    -- Proof comment: linearity of `condExp` isolates the fixed `X⁻` correction term.
    rw [MeasureTheory.ae_all_iff]
    intro n
    exact condExp_add (hXn.1 n) hXneg ℱ
  filter_upwards [hYn_cond, hshift_add] with ω hω_cond hω_add
  intro n
  have hω_real :
      P[Xn n | ℱ] ω = P[Yn n | ℱ] ω - P[fun ω ↦ (X ω)⁻ | ℱ] ω := by
    linarith [hω_add n]
  -- Proof comment: coerce the real subtraction to `EReal`, then replace the shifted
  -- conditional expectation by its `condLExp` form.
  calc
    ((P[Xn n | ℱ] ω : ℝ) : EReal)
        = (((P[Yn n | ℱ] ω : ℝ) : EReal) -
            ((P[fun ω ↦ (X ω)⁻ | ℱ] ω : ℝ) : EReal)) := by
              simpa [EReal.coe_sub] using congrArg (fun t : ℝ ↦ (t : EReal)) hω_real
    _ = (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal) -
          ((P[fun ω ↦ (X ω)⁻ | ℱ] ω : ℝ) : EReal) := by
            rw [hω_cond n]

-- Proof sketch: apply monotone convergence to the nonnegative conditional expectations of the
-- shifted truncations `Xn + X⁻`, identify the limiting positive and negative parts via `condLExp`,
-- and then subtract the common `condLExp` term coming from `X⁻`.
/-- If `X⁻ ∈ L¹(P)`, then the lower conditional expectation of `X` with respect to
`ℱ` is the almost-sure monotone limit of the conditional expectations of any admissible increasing
integrable approximation of `X`. Consequently, this limit does not depend on the chosen
approximation sequence. -/
theorem ae_tendsto_condExp_of_isIncreasingIntegrableApprox
    (hℱ : ℱ ≤ mΩ) {X : Ω → ℝ} (hXneg : Integrable (fun ω ↦ (X ω)⁻) P) {Xn : ℕ → Ω → ℝ}
    (hXn : IsIncreasingIntegrableApprox P X Xn) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (P[Xn n | ℱ] ω : EReal)) atTop
      (nhds (lowerCondExp P ℱ X ω)) := by
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ Xn n ω + (X ω)⁻
  have hYn_int : ∀ n, Integrable (Yn n) P := fun n ↦ (hXn.1 n).add hXneg
  have hYn_nonneg : ∀ n, 0 ≤ᵐ[P] Yn n := by
    -- Proof comment: the lower bound `-X⁻ ≤ Xn n` turns the shifted sequence nonnegative.
    intro n
    filter_upwards with ω
    have hω := hXn.2.1 n ω
    dsimp [Yn]
    linarith
  have hYn_mono : Monotone Yn := by
    -- Proof comment: adding the fixed shift `X⁻` preserves monotonicity.
    intro m n hmn ω
    dsimp [Yn]
    exact add_le_add (hXn.2.2.1 hmn ω) le_rfl
  have hYn_lim : ∀ ω, Tendsto (fun n ↦ Yn n ω) atTop (nhds ((X ω)⁺)) := by
    -- Keep the convergence proof in the nonnegative shifted world and only
    -- subtract the fixed correction after the native `condLExp` limit is known.
    intro ω
    have hω_add :
        Tendsto (fun n ↦ Xn n ω + (X ω)⁻) atTop (nhds (X ω + (X ω)⁻)) :=
      (hXn.2.2.2 ω).add tendsto_const_nhds
    have hω_pos : X ω + (X ω)⁻ = (X ω)⁺ := by
      linarith [posPart_sub_negPart (X ω)]
    simpa [Yn, hω_pos] using hω_add
  have hcond_limit :
      ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal)) atTop
          (nhds ((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) : EReal)) :=
    ae_tendsto_coe_condLExp_of_nonneg_monotone_limit (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hYn_int
      hYn_nonneg hYn_mono hYn_lim
  have hshift :
      ∀ᵐ ω ∂P, ∀ n,
        ((P[Xn n | ℱ] ω : ℝ) : EReal) =
          (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal) -
            ((P[fun ω ↦ (X ω)⁻ | ℱ] ω : ℝ) : EReal) :=
    shiftedCondExpSubCorrection_ae (mΩ := mΩ) (P := P) (ℱ := ℱ) hXneg hXn
  have hneg_cond :
      (fun ω ↦ ((P[fun ω ↦ (X ω)⁻ | ℱ] ω : ℝ) : EReal)) =ᵐ[P]
        fun ω ↦ (P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁻) | ℱ] ω : EReal) :=
    @ae_coe_condExp_eq_condLExp_of_nonneg Ω mΩ P _ ℱ (fun ω ↦ (X ω)⁻)
      (Filter.Eventually.of_forall fun ω ↦ negPart_nonneg (X ω)) hXneg
  have hlower :
      lowerCondExp P ℱ X =ᵐ[P] fun ω ↦
        (P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : EReal) -
          P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁻) | ℱ] ω :=
    lowerCondExp_posPartNegPart_ae (mΩ := mΩ) (P := P) (ℱ := ℱ)
  filter_upwards [hcond_limit, hshift, hneg_cond, hlower] with ω hω_limit hω_shift hω_neg hω_lower
  let c : ℝ := P[fun ω ↦ (X ω)⁻ | ℱ] ω
  have hsub_limit :
      Tendsto
        (fun n ↦ (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal) - (c : EReal)) atTop
        (nhds
          (((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) : EReal) - (c : EReal))) := by
    have hpair :
        Tendsto
          (fun n ↦ ((P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal), ((-c : ℝ) : EReal)))
          atTop
          (nhds
            ((((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) : EReal),
              ((-c : ℝ) : EReal)))) :=
      hω_limit.prodMk_nhds tendsto_const_nhds
    have hadd_limit :
        Tendsto
          (fun n ↦ (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal) +
            ((-c : ℝ) : EReal)) atTop
          (nhds
            (((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) : EReal) +
              ((-c : ℝ) : EReal))) := by
      exact
        (EReal.continuousAt_add (p := (((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) :
            EReal), ((-c : ℝ) : EReal)))
          (Or.inr (EReal.coe_ne_bot (-c))) (Or.inr (EReal.coe_ne_top (-c)))).tendsto.comp hpair
    simpa only [sub_eq_add_neg, EReal.coe_neg] using hadd_limit
  have htarget :
      (((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) : EReal) - (c : EReal)) =
        lowerCondExp P ℱ X ω := by
    calc
      (((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) : EReal) - (c : EReal))
          = (((P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : ENNReal) : EReal) -
              P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁻) | ℱ] ω) := by
                rw [show (c : EReal) =
                  (P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁻) | ℱ] ω : EReal) by simpa [c] using hω_neg]
      _ = lowerCondExp P ℱ X ω := hω_lower.symm
  have hseq :
      (fun n ↦ (P[Xn n | ℱ] ω : EReal)) =
        fun n ↦ (P⁻[fun ω ↦ ENNReal.ofReal (Yn n ω) | ℱ] ω : EReal) - (c : EReal) := by
    funext n
    simpa [c] using hω_shift n
  -- Proof comment: the shifted nonnegative sequence converges by the native `condLExp` theorem,
  -- and continuity of addition with a finite real constant transports that limit back to the
  -- original signed conditional expectations.
  rw [hseq, ← htarget]
  exact hsub_limit

-- Decompose `X = X⁺ - X⁻`, compare the two integrable parts with their conditional Lebesgue
-- expectations, and use linearity of `condExp`.
/-- For integrable `X`, the lower-integrable extension agrees almost surely with the usual
conditional expectation coerced to `EReal`. -/
theorem lowerCondExp_ae_eq_condExp (hℱ : ℱ ≤ mΩ) {X : Ω → ℝ} (hX : Integrable X P) :
    lowerCondExp P ℱ X =ᵐ[P] fun ω ↦ (P[X | ℱ] ω : EReal) := by
  have hpos_cond :
      (fun ω ↦ ((P[fun ω ↦ (X ω)⁺ | ℱ] ω : ℝ) : EReal)) =ᵐ[P]
        fun ω ↦ (P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁺) | ℱ] ω : EReal) :=
    @ae_coe_condExp_eq_condLExp_of_nonneg Ω mΩ P _ ℱ (fun ω ↦ (X ω)⁺)
      (Filter.Eventually.of_forall fun ω ↦ posPart_nonneg (X ω)) hX.pos_part
  have hneg_cond :
      (fun ω ↦ ((P[fun ω ↦ (X ω)⁻ | ℱ] ω : ℝ) : EReal)) =ᵐ[P]
        fun ω ↦ (P⁻[fun ω ↦ ENNReal.ofReal ((X ω)⁻) | ℱ] ω : EReal) :=
    @ae_coe_condExp_eq_condLExp_of_nonneg Ω mΩ P _ ℱ (fun ω ↦ (X ω)⁻)
      (Filter.Eventually.of_forall fun ω ↦ negPart_nonneg (X ω)) hX.neg_part
  have hX_decomp : (fun ω ↦ (X ω)⁺ - (X ω)⁻) = X := by
    funext ω
    exact posPart_sub_negPart (X ω)
  have hcond_sub :
      P[fun ω ↦ (X ω)⁺ - (X ω)⁻ | ℱ] =ᵐ[P]
        fun ω ↦ P[fun ω ↦ (X ω)⁺ | ℱ] ω - P[fun ω ↦ (X ω)⁻ | ℱ] ω :=
    condExp_sub hX.pos_part hX.neg_part ℱ
  have hcond_X :
      P[fun ω ↦ (X ω)⁺ - (X ω)⁻ | ℱ] =ᵐ[P] P[X | ℱ] :=
    MeasureTheory.condExp_congr_ae <| Filter.Eventually.of_forall <| congrFun hX_decomp
  filter_upwards [lowerCondExp_posPartNegPart_ae (mΩ := mΩ) (P := P) (ℱ := ℱ) (X := X),
    hpos_cond, hneg_cond, hcond_sub, hcond_X] with ω hω_parts hω_pos_cond hω_neg_cond hω_sub hω_X
  -- Proof comment: after rewriting both `condLExp` terms and using linearity of `condExp`,
  -- the remaining identity is just the real equality `X = X⁺ - X⁻` viewed in `EReal`.
  rw [hω_parts, ← hω_pos_cond, ← hω_neg_cond]
  have hω_real :
      P[fun ω ↦ (X ω)⁺ | ℱ] ω - P[fun ω ↦ (X ω)⁻ | ℱ] ω = P[X | ℱ] ω :=
    hω_sub.symm.trans hω_X
  simpa [EReal.coe_sub] using congrArg (fun t : ℝ ↦ (t : EReal)) hω_real

-- Compare the positive and negative parts using `condLExp_mono` and the order laws for
-- subtraction in `EReal`.
/-- If `X ≤ Y` almost surely and the negative part of `X` is integrable, then the lower
conditional expectation of `X` is almost surely at most that of `Y`. -/
theorem lowerCondExp_mono (hℱ : ℱ ≤ mΩ)
    {X Y : Ω → ℝ} (hXneg : Integrable (fun ω ↦ (X ω)⁻) P) (hXY : X ≤ᵐ[P] Y) :
    lowerCondExp P ℱ X ≤ᵐ[P] lowerCondExp P ℱ Y := by
  have hpos :
      (fun ω ↦ ENNReal.ofReal ((X ω)⁺)) ≤ᵐ[P] fun ω ↦ ENNReal.ofReal ((Y ω)⁺) := by
    filter_upwards [hXY] with ω hω
    exact ENNReal.ofReal_le_ofReal (max_le_max hω le_rfl)
  have hneg :
      (fun ω ↦ ENNReal.ofReal ((Y ω)⁻)) ≤ᵐ[P] fun ω ↦ ENNReal.ofReal ((X ω)⁻) := by
    filter_upwards [hXY] with ω hω
    exact ENNReal.ofReal_le_ofReal (max_le_max (neg_le_neg hω) le_rfl)
  filter_upwards [condLExp_mono (mΩ := ℱ) hpos, condLExp_mono (mΩ := ℱ) hneg,
    lowerCondExp_posPartNegPart_ae (mΩ := mΩ) (P := P) (ℱ := ℱ) (X := X),
    lowerCondExp_posPartNegPart_ae (mΩ := mΩ) (P := P) (ℱ := ℱ) (X := Y)] with ω hω_pos hω_neg hω_X hω_Y
  rw [hω_X, hω_Y]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hω_pos)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hω_neg)

end Probability

end MeasureTheory
