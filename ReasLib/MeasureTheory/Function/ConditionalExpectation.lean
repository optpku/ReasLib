module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Tactic.Linarith
import ReasLib.Topology.Order.Connected
import Mathlib.Topology.Order.IntermediateValue

public section

open scoped MeasureTheory

namespace MeasureTheory

universe u v

section Elementary

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- For integrable real functions `X` and `Y`, conditional expectation commutes almost everywhere
with the affine combination `c • X + Y`. -/
theorem condExp_smul_add {ℱ : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (c : ℝ) (hX : Integrable X P) (hY : Integrable Y P) :
    P[c • X + Y | ℱ] =ᵐ[P] c • P[X | ℱ] + P[Y | ℱ] := by
  calc
    P[c • X + Y | ℱ] =ᵐ[P] P[c • X | ℱ] + P[Y | ℱ] := condExp_add (hX.smul c) hY ℱ
    _ =ᵐ[P] c • P[X | ℱ] + P[Y | ℱ] := (condExp_smul c X ℱ).add Filter.EventuallyEq.rfl

/-- If `X` and `X * Y` are integrable and `Y` is measurable with respect to `ℱ`, then
conditioning `X * Y` on `ℱ` gives the product of the conditional expectation of `X` and `Y`
almost everywhere. -/
theorem condExp_mul_of_measurable_right {ℱ : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX : Integrable X P) (hXY : Integrable (X * Y) P)
    (hY_meas : Measurable[ℱ] Y) :
    P[X * Y | ℱ] =ᵐ[P] P[X | ℱ] * Y :=
  condExp_mul_of_stronglyMeasurable_right hY_meas.stronglyMeasurable hXY hX

/-- An integrable real function measurable with respect to a sub-σ-algebra `ℱ` agrees almost
everywhere with its conditional expectation, provided the trimmed measure is σ-finite. -/
theorem condExp_of_measurable_ae_eq {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {Y : Ω → ℝ}
    [SigmaFinite (P.trim hℱ)] (hY : Integrable Y P) (hY_meas : Measurable[ℱ] Y) :
    P[Y | ℱ] =ᵐ[P] Y :=
  Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hℱ hY_meas.stronglyMeasurable hY

/-- An integrable ambient-measurable real function agrees almost everywhere with its conditional
expectation on its generated σ-algebra, provided the trimmed measure is σ-finite. -/
theorem condExp_comap_self_ae_eq {Y : Ω → ℝ} (hY : Integrable Y P) (hY_meas : Measurable[mΩ] Y)
    [SigmaFinite (P.trim hY_meas.comap_le)] :
    P[Y | MeasurableSpace.comap Y (borel ℝ)] =ᵐ[P] Y :=
  Filter.EventuallyEq.of_eq <|
    condExp_of_stronglyMeasurable hY_meas.comap_le (comap_measurable Y).stronglyMeasurable hY

/-- If `𝒢 ≤ ℱ` and the measure trimmed to the ambient sub-σ-algebra `ℱ` is σ-finite,
conditioning the `𝒢`-conditional expectation of a real function on `ℱ` leaves it unchanged
almost everywhere. -/
theorem condExp_tower_right_ae_eq {ℱ 𝒢 : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) (h𝒢ℱ : 𝒢 ≤ ℱ)
    [SigmaFinite (P.trim hℱ)] {X : Ω → ℝ} :
    P[P[X | 𝒢] | ℱ] =ᵐ[P] P[X | 𝒢] := by
  refine Filter.EventuallyEq.of_eq ?_
  exact condExp_of_stronglyMeasurable hℱ (stronglyMeasurable_condExp.mono h𝒢ℱ)
    integrable_condExp

end Elementary

section FiniteMeasure

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {P : Measure[mΩ] Ω} [IsFiniteMeasure P]

/-- If `X` stays strictly above `c` almost surely, then its
conditional expectation cannot equal `c` on a set of positive measure. -/
private lemma condExp_ne_const_of_ae_gt {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X : Ω → ℝ}
    (hX : Integrable X P) {c : ℝ} (hcX : ∀ᵐ ω ∂P, c < X ω) :
    ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ c := by
  let A : Set Ω := {ω | P[X | ℱ] ω = c}
  have hAℱ : @MeasurableSet Ω ℱ A := by
    -- The equality event is `ℱ`-measurable because conditional expectation is `ℱ`-measurable.
    simpa [A] using
      measurableSet_eq_fun (stronglyMeasurable_condExp (μ := P) (m := ℱ) (f := X)).measurable
        measurable_const
  have hA : @MeasurableSet Ω mΩ A := hℱ A hAℱ
  have hsub_pos : ∀ᵐ ω ∂P.restrict A, 0 < X ω - c := by
    -- Restrict the strict lower bound to the equality event.
    exact (ae_restrict_iff' hA).2 <|
      hcX.mono fun ω hω hωA ↦ by
        linarith
  have hsub_nonneg : 0 ≤ᵐ[ P.restrict A] fun ω ↦ X ω - c :=
    hsub_pos.mono fun ω hω ↦ le_of_lt hω
  have hsub_int : IntegrableOn (fun ω ↦ X ω - c) A P :=
    (hX.sub (integrable_const c)).integrableOn
  have hcond_zero : ∀ᵐ ω ∂P.restrict A, P[(fun ω ↦ X ω - c) | ℱ] ω = 0 := by
    -- On `A`, the conditional expectation of `X - c` vanishes because `P[X | ℱ] = c`.
    exact (ae_restrict_iff' hA).2 <|
      (condExp_sub hX (integrable_const c) ℱ).mono fun ω hω hωA ↦ by
        rw [condExp_const hℱ c] at hω
        change P[X | ℱ] ω = c at hωA
        change P[(fun ω ↦ X ω - c) | ℱ] ω = P[X | ℱ] ω - c at hω
        rw [hω, hωA, sub_self]
  have hset_zero : ∫ ω in A, (X ω - c) ∂P = 0 := by
    -- The restricted integral agrees with the conditional expectation,
    -- and the latter is zero on `A`.
    calc
      ∫ ω in A, (X ω - c) ∂P = ∫ ω in A, P[(fun ω ↦ X ω - c) | ℱ] ω ∂P := by
        symm
        exact setIntegral_condExp hℱ (hX.sub (integrable_const c)) hAℱ
      _ = ∫ ω, 0 ∂P.restrict A := by
        exact integral_congr_ae hcond_zero
      _ = 0 := by simp
  have hsub_zero : (fun ω ↦ X ω - c) =ᵐ[P.restrict A] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hsub_nonneg hsub_int).1 hset_zero
  have hfalse : ∀ᵐ ω ∂P.restrict A, False := by
    -- A point in `A` would force `X ω - c` to be both positive and zero.
    filter_upwards [hsub_pos, hsub_zero] with ω hωpos hωzero
    have : (0 : ℝ) < 0 := by
      simp [hωzero] at hωpos
    exact (lt_irrefl (0 : ℝ)) this
  have hnotA : ∀ᵐ ω ∂P, ω ∉ A := by
    have hnotA' : ∀ᵐ ω ∂P, ω ∈ A → False := (ae_restrict_iff' hA).1 hfalse
    simpa using hnotA'
  simpa [A] using hnotA

/-- If `X` stays strictly below `c` almost surely, then its
conditional expectation cannot equal `c` on a set of positive measure. -/
private lemma condExp_ne_const_of_ae_lt {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X : Ω → ℝ}
    (hX : Integrable X P) {c : ℝ} (hXc : ∀ᵐ ω ∂P, X ω < c) :
    ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ c := by
  have hneg : ∀ᵐ ω ∂P, -c < -X ω := by
    -- Negating swaps a strict upper bound into a strict lower bound.
    filter_upwards [hXc] with ω hω
    linarith
  have hne_neg : ∀ᵐ ω ∂P, P[-X | ℱ] ω ≠ -c :=
    condExp_ne_const_of_ae_gt (Ω := Ω) (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hX.neg hneg
  -- Translate the exclusion statement back through `condExp_neg`.
  filter_upwards [condExp_neg (μ := P) (m := ℱ) X, hne_neg] with ω hω hωne hωeq
  apply hωne
  simpa [hωeq] using hω

/-- On a finite measure space, if an integrable real-valued random variable takes values almost
surely in an interval (an order-connected set), its conditional expectation with respect to a
sub-σ-algebra also takes values almost surely in that interval. -/
theorem condExp_mem_interval_ae {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {I : Set ℝ}
    (hI : Set.OrdConnected I) {X : Ω → ℝ} (hX : Integrable X P)
    (hXI : ∀ᵐ ω ∂P, X ω ∈ I) :
    ∀ᵐ ω ∂P, P[X | ℱ] ω ∈ I := by
  -- Use closed-convex membership for the closed hull and exclude any open endpoints.
  rcases hI.isPreconnected.mem_intervals with hI | hI | hI | hI | hI | hI | hI | hI | hI | hI
  · -- Closed bounded intervals are handled directly by the closed-convex lemma.
    rw [hI] at hXI ⊢
    exact Convex.condExp_mem hℱ hX isClosed_Icc (convex_Icc _ _) hXI
  · -- For `[a, b)`, first stay inside `[a, b]`, then exclude the open upper endpoint.
    rw [hI] at hXI ⊢
    have hclosed : ∀ᵐ ω ∂P, P[X | ℱ] ω ∈ Set.Icc (sInf I) (sSup I) :=
      Convex.condExp_mem hℱ hX isClosed_Icc (convex_Icc _ _) <|
        hXI.mono fun ω hω ↦ ⟨hω.1, le_of_lt hω.2⟩
    have hlt : ∀ᵐ ω ∂P, X ω < sSup I := hXI.mono fun ω hω ↦ hω.2
    have hne : ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ sSup I :=
      condExp_ne_const_of_ae_lt (Ω := Ω) (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hX hlt
    filter_upwards [hclosed, hne] with ω hω_closed hω_ne
    exact ⟨hω_closed.1, lt_of_le_of_ne hω_closed.2 fun hEq ↦ hω_ne hEq⟩
  · -- For `(a, b]`, use `[a, b]` as the closed hull and exclude the lower endpoint.
    rw [hI] at hXI ⊢
    have hclosed : ∀ᵐ ω ∂P, P[X | ℱ] ω ∈ Set.Icc (sInf I) (sSup I) :=
      Convex.condExp_mem hℱ hX isClosed_Icc (convex_Icc _ _) <|
        hXI.mono fun ω hω ↦ ⟨le_of_lt hω.1, hω.2⟩
    have hgt : ∀ᵐ ω ∂P, sInf I < X ω := hXI.mono fun ω hω ↦ hω.1
    have hne : ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ sInf I :=
      condExp_ne_const_of_ae_gt (Ω := Ω) (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hX hgt
    filter_upwards [hclosed, hne] with ω hω_closed hω_ne
    exact ⟨lt_of_le_of_ne hω_closed.1 fun hEq ↦ hω_ne hEq.symm, hω_closed.2⟩
  · -- For `(a, b)`, use `[a, b]` as the closed hull and exclude both endpoints.
    rw [hI] at hXI ⊢
    have hclosed : ∀ᵐ ω ∂P, P[X | ℱ] ω ∈ Set.Icc (sInf I) (sSup I) :=
      Convex.condExp_mem hℱ hX isClosed_Icc (convex_Icc _ _) <|
        hXI.mono fun ω hω ↦ ⟨le_of_lt hω.1, le_of_lt hω.2⟩
    have hgt : ∀ᵐ ω ∂P, sInf I < X ω := hXI.mono fun ω hω ↦ hω.1
    have hlt : ∀ᵐ ω ∂P, X ω < sSup I := hXI.mono fun ω hω ↦ hω.2
    have hne_low : ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ sInf I :=
      condExp_ne_const_of_ae_gt (Ω := Ω) (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hX hgt
    have hne_high : ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ sSup I :=
      condExp_ne_const_of_ae_lt (Ω := Ω) (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hX hlt
    filter_upwards [hclosed, hne_low, hne_high] with ω hω_closed hω_low hω_high
    exact ⟨lt_of_le_of_ne hω_closed.1 fun hEq ↦ hω_low hEq.symm,
      lt_of_le_of_ne hω_closed.2 fun hEq ↦ hω_high hEq⟩
  · -- Closed upper rays are already closed and convex.
    rw [hI] at hXI ⊢
    exact Convex.condExp_mem hℱ hX isClosed_Ici (convex_Ici _) hXI
  · -- For open upper rays, use the closed hull `Ici` and exclude the lower endpoint.
    rw [hI] at hXI ⊢
    have hclosed : ∀ᵐ ω ∂P, P[X | ℱ] ω ∈ Set.Ici (sInf I) :=
      Convex.condExp_mem hℱ hX isClosed_Ici (convex_Ici _) <|
        hXI.mono fun ω hω ↦ by simpa using le_of_lt hω
    have hgt : ∀ᵐ ω ∂P, sInf I < X ω := hXI
    have hne : ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ sInf I :=
      condExp_ne_const_of_ae_gt (Ω := Ω) (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hX hgt
    filter_upwards [hclosed, hne] with ω hω_closed hω_ne
    exact lt_of_le_of_ne hω_closed fun hEq ↦ hω_ne hEq.symm
  · -- Closed lower rays are also direct applications of the closed-convex lemma.
    rw [hI] at hXI ⊢
    exact Convex.condExp_mem hℱ hX isClosed_Iic (convex_Iic _) hXI
  · -- For open lower rays, use the closed hull `Iic` and exclude the upper endpoint.
    rw [hI] at hXI ⊢
    have hclosed : ∀ᵐ ω ∂P, P[X | ℱ] ω ∈ Set.Iic (sSup I) :=
      Convex.condExp_mem hℱ hX isClosed_Iic (convex_Iic _) <|
        hXI.mono fun ω hω ↦ by simpa using le_of_lt hω
    have hlt : ∀ᵐ ω ∂P, X ω < sSup I := hXI
    have hne : ∀ᵐ ω ∂P, P[X | ℱ] ω ≠ sSup I :=
      condExp_ne_const_of_ae_lt (Ω := Ω) (mΩ := mΩ) (P := P) (ℱ := ℱ) hℱ hX hlt
    filter_upwards [hclosed, hne] with ω hω_closed hω_ne
    exact lt_of_le_of_ne hω_closed fun hEq ↦ hω_ne hEq
  · -- The whole line needs no work.
    rw [hI]
    simp
  · -- If `I = ∅`, the hypothesis already says the exceptional set has full measure zero.
    rw [hI] at hXI ⊢
    simpa using hXI

/-- If an integrable real function `X` lies almost surely in an order-connected set `I`
under a finite measure, then `X = c` almost surely on the event where its conditional
expectation equals a frontier point `c` of `I`. -/
theorem ae_eq_const_on_condExp_eq_of_mem_frontier
    {ℱ : MeasurableSpace Ω} {I : Set ℝ} {X : Ω → ℝ} (hℱ : ℱ ≤ mΩ)
    (hX : Integrable X P) (hXI : ∀ᵐ ω ∂P, X ω ∈ I) (hI : Set.OrdConnected I)
    {c : ℝ} (hc : c ∈ frontier I) :
    X =ᵐ[P.restrict {ω | P[X | ℱ] ω = c}] fun _ ↦ c := by
  let A : Set Ω := {ω | P[X | ℱ] ω = c}
  let Y : Ω → ℝ := P[X | ℱ]
  have hA : MeasurableSet[ℱ] A := by
    have hY : Measurable[ℱ] Y :=
      (stronglyMeasurable_condExp : StronglyMeasurable[ℱ] Y).measurable
    change MeasurableSet[ℱ] (Y ⁻¹' {c})
    exact hY isClosed_singleton.measurableSet
  -- An order-connected domain lies on one side of each frontier point.
  rcases hI.subset_Ici_or_subset_Iic_of_mem_frontier hc with h_right | h_left
  · have h_nonneg : 0 ≤ᵐ[P.restrict A] fun ω ↦ X ω - c := by
      -- Proof comment: on the boundary event, the interval constraint puts `X` on the
      -- right-hand side of `c`.
      change ∀ᵐ ω ∂P.restrict A, 0 ≤ X ω - c
      rw [ae_restrict_iff' (hℱ _ hA)]
      filter_upwards [hXI] with ω hω hAω
      exact sub_nonneg.mpr (h_right hω)
    have h_int : Integrable (fun ω ↦ X ω - c) (P.restrict A) :=
      hX.restrict.sub (integrable_const c).restrict
    have hY_eq_c : Y =ᵐ[P.restrict A] fun _ ↦ c := by
      change ∀ᵐ ω ∂P.restrict A, Y ω = c
      rw [ae_restrict_iff' (hℱ _ hA)]
      exact Filter.Eventually.of_forall fun ω hω ↦ by simpa [A, Y] using hω
    have hcond :
        ∫ ω, Y ω ∂P.restrict A = ∫ ω, X ω ∂P.restrict A := by
      simpa [Y] using (setIntegral_condExp hℱ hX hA)
    have hzero : ∫ ω, (X ω - c) ∂P.restrict A = 0 := by
      -- Proof comment: the defining property of conditional expectation makes the centered
      -- variable have zero integral on the measurable event `A`.
      calc
        ∫ ω, (X ω - c) ∂P.restrict A
            = ∫ ω, X ω ∂P.restrict A - ∫ ω, c ∂P.restrict A := by
                simpa using
                  (integral_sub' hX.restrict (integrable_const c).restrict)
        _ = ∫ ω, Y ω ∂P.restrict A - ∫ ω, c ∂P.restrict A := by rw [← hcond]
        _ = 0 := by rw [integral_congr_ae hY_eq_c, sub_self]
    have h_ae_zero : (fun ω ↦ X ω - c) =ᵐ[P.restrict A] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).1 hzero
    filter_upwards [h_ae_zero] with ω hω
    have hω' : X ω - c = 0 := by simpa using hω
    linarith
  · have h_nonneg : 0 ≤ᵐ[P.restrict A] fun ω ↦ c - X ω := by
      -- Proof comment: in the complementary geometry branch, every interval point lies to the
      -- left of `c`.
      change ∀ᵐ ω ∂P.restrict A, 0 ≤ c - X ω
      rw [ae_restrict_iff' (hℱ _ hA)]
      filter_upwards [hXI] with ω hω hAω
      exact sub_nonneg.mpr (h_left hω)
    have h_int : Integrable (fun ω ↦ c - X ω) (P.restrict A) :=
      (integrable_const c).restrict.sub hX.restrict
    have hY_eq_c : Y =ᵐ[P.restrict A] fun _ ↦ c := by
      change ∀ᵐ ω ∂P.restrict A, Y ω = c
      rw [ae_restrict_iff' (hℱ _ hA)]
      exact Filter.Eventually.of_forall fun ω hω ↦ by simpa [A, Y] using hω
    have hcond :
        ∫ ω, Y ω ∂P.restrict A = ∫ ω, X ω ∂P.restrict A := by
      simpa [Y] using (setIntegral_condExp hℱ hX hA)
    have hzero : ∫ ω, (c - X ω) ∂P.restrict A = 0 := by
      calc
        ∫ ω, (c - X ω) ∂P.restrict A
            = ∫ ω, c ∂P.restrict A - ∫ ω, X ω ∂P.restrict A := by
                simpa using
                  (integral_sub' (integrable_const c).restrict hX.restrict)
        _ = ∫ ω, c ∂P.restrict A - ∫ ω, Y ω ∂P.restrict A := by rw [← hcond]
        _ = 0 := by rw [integral_congr_ae hY_eq_c, sub_self]
    have h_ae_zero : (fun ω ↦ c - X ω) =ᵐ[P.restrict A] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).1 hzero
    filter_upwards [h_ae_zero] with ω hω
    have hω' : c - X ω = 0 := by simpa using hω
    linarith

end FiniteMeasure

section L2

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]

/-- Under a probability measure `P`, the conditional expectation of a square-integrable real
function `X` onto a sub-σ-algebra `ℱ` minimizes the extended L² error among square-integrable
real functions measurable with respect to `ℱ`. -/
theorem eLpNorm_sub_condExp_le {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hY_meas : Measurable[ℱ] Y) :
    eLpNorm (X - P[X | ℱ]) 2 P ≤ eLpNorm (X - Y) 2 P := by
  let X₂ := hX.toLp X
  let Y₂ := hY.toLp Y
  let U := @lpMeas Ω ℝ ℝ _ _ _ ℱ mΩ 2 P
  -- The L² conditional expectation is the orthogonal projection onto the measurable classes.
  let C : U := condExpL2 ℝ ℝ hℱ X₂
  have hY_mem : Y₂ ∈ U :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨Y, hY_meas.stronglyMeasurable, hY.coeFn_toLp⟩
  have hmin : ‖X₂ - (C : Lp ℝ 2 P)‖ = ⨅ Z : U, ‖X₂ - Z‖ := by
    apply (U.norm_eq_iInf_iff_inner_eq_zero C.property).2
    intro Z hZ
    have hZ_meas : AEStronglyMeasurable[ℱ] (Z : Ω → ℝ) P :=
      mem_lpMeas_iff_aestronglyMeasurable.mp hZ
    change inner ℝ (X₂ - (C : Lp ℝ 2 P)) Z = 0
    rw [inner_sub_left, show inner ℝ (C : Lp ℝ 2 P) Z = inner ℝ X₂ Z from
      inner_condExpL2_eq_inner_fun hℱ X₂ Z hZ_meas, sub_self]
  have hproj : ‖X₂ - (C : Lp ℝ 2 P)‖ ≤ ‖X₂ - Y₂‖ := by
    rw [hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨Y₂, hY_mem⟩ : U)
  have hdist : edist X₂ (C : Lp ℝ 2 P) ≤ edist X₂ Y₂ := by
    simpa only [Lp.edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal hproj
  -- Transport the distance bound from L² classes to the original functions.
  have hC : ((C : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] P[X | ℱ] :=
    hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) hℱ
  rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae (hX.coeFn_toLp.sub hC),
    eLpNorm_congr_ae (hX.coeFn_toLp.sub hY.coeFn_toLp)] at hdist
  exact hdist

end L2

section Lp

open Filter
open scoped ENNReal Topology

/-- On a finite-measure space, if a sequence of real-valued `Lᵖ` functions converges in the
extended `Lᵖ` seminorm to `X ∈ Lᵖ` for `p ≥ 1`, then their conditional expectations with
respect to a fixed sub-σ-algebra converge in the same seminorm to the conditional expectation
of `X`. -/
theorem tendsto_eLpNorm_condExp_sub_of_tendsto_eLpNorm {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X : Ω → ℝ} {XSeq : ℕ → Ω → ℝ}
    (hX : MemLp X p μ) (hXSeq : ∀ n, MemLp (XSeq n) p μ)
    (h_tendsto : Tendsto (fun n ↦ eLpNorm (XSeq n - X) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (μ[XSeq n | ℱ] - μ[X | ℱ]) p μ) atTop (𝓝 0) := by
  have hp_one : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hX_int : Integrable X μ :=
    memLp_one_iff_integrable.1 <| hX.mono_exponent hp_one
  have hterm_bound :
      ∀ n, eLpNorm (μ[XSeq n | ℱ] - μ[X | ℱ]) p μ ≤ eLpNorm (XSeq n - X) p μ := by
    intro n
    have hXSeq_int : Integrable (XSeq n) μ :=
      memLp_one_iff_integrable.1 <| (hXSeq n).mono_exponent hp_one
    -- Apply contraction after moving the difference inside the conditional expectation.
    calc
      eLpNorm (μ[XSeq n | ℱ] - μ[X | ℱ]) p μ = eLpNorm (μ[XSeq n - X | ℱ]) p μ :=
        eLpNorm_congr_ae (condExp_sub hXSeq_int hX_int ℱ).symm
      _ ≤ eLpNorm (XSeq n - X) p μ := eLpNorm_condExp_le_eLpNorm (XSeq n - X) hp_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto
    (fun _ ↦ zero_le) hterm_bound

end Lp

variable {Ω : Type u} [MeasurableSpace Ω]
variable {S : Type v} [mS : MeasurableSpace S]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : Ω → ℝ} {Y : Ω → S}

/-- For a probability measure `P`, an integrable real-valued function `X`, and a measurable
map `Y`, the conditional expectation of `X` given `Y` is taken with respect to `mS.comap Y`.
Its integral over any set measurable in that pullback σ-algebra equals the integral of `X`
over the same set. -/
theorem setIntegral_condExp_comap
    (hX : Integrable X P) (hY : Measurable Y) {s : Set Ω}
    (hs : MeasurableSet[mS.comap Y] s) :
    ∫ ω in s, P[X | mS.comap Y] ω ∂P = ∫ ω in s, X ω ∂P :=
  MeasureTheory.setIntegral_condExp hY.comap_le hX hs

end MeasureTheory
