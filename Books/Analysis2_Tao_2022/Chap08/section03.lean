module

public import ReasLib.MeasureTheory.Integral.EReal
public import ReasLib.MeasureTheory.Integral.UpperLower
public import ReasLib.MeasureTheory.Integral.PointwiseConvergence
public import Mathlib.Algebra.Order.Group.PosPart

@[expose] public section

section Chap08
section Section03

/- Definition 8.8: let `Ω ⊆ ℝ^n` be measurable. A measurable function `f` is absolutely
integrable on `Ω` iff the Lebesgue integral over `Ω` of `|f|` is finite. -/
#check (MeasureTheory.EReal.IsAbsolutelyIntegrableOn : ∀ {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : Ω → EReal),
   Prop)

/-- Definition 8.9: for a real-valued function `f`, define its positive and negative parts
by `f⁺ x = max (f x) 0` and `f⁻ x = -min (f x) 0`. -/
def positiveNegativeParts {α : Type*} (f : α → ℝ) : (α → ℝ) × (α → ℝ) :=
  (fun x => max (f x) 0, fun x => -min (f x) 0)

/-- Helper for Proposition 8.9: the positive part `max (f x) 0` is nonnegative. -/
lemma helperForProposition_8_9_posPart_nonneg
    {α : Type*} (f : α → ℝ) (x : α) :
    0 ≤ max (f x) 0 := by
  exact le_max_right (f x) 0

/-- Helper for Proposition 8.9: the negative part `-min (f x) 0` is nonnegative. -/
lemma helperForProposition_8_9_negPart_nonneg
    {α : Type*} (f : α → ℝ) (x : α) :
    0 ≤ -min (f x) 0 := by
  have hmin : min (f x) 0 ≤ 0 := min_le_right (f x) 0
  exact neg_nonneg.mpr hmin

/-- Helper for Proposition 8.9: pointwise decomposition `f = f⁺ - f⁻` using `max/min`. -/
lemma helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise
    {α : Type*} (f : α → ℝ) (x : α) :
    f x = max (f x) 0 - (-min (f x) 0) := by
  simpa [sub_eq_add_neg] using (max_add_min (f x) 0).symm

/-- Helper for Proposition 8.9: pointwise decomposition `|f| = f⁺ + f⁻` using `max/min`. -/
lemma helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise
    {α : Type*} (f : α → ℝ) (x : α) :
    |f x| = max (f x) 0 + -min (f x) 0 := by
  simpa [sub_eq_add_neg] using (max_sub_min_eq_abs (f x) 0).symm

/-- Proposition 8.9: for a real-valued function `f`, defining
`f⁺ x := max (f x) 0` and `f⁻ x := -min (f x) 0`, one has
`f⁺ ≥ 0`, `f⁻ ≥ 0`, `f = f⁺ - f⁻`, and `|f| = f⁺ + f⁻` pointwise. -/
theorem proposition_8_9
    {α : Type*} (f : α → ℝ) :
    (∀ x : α, 0 ≤ max (f x) 0) ∧
      (∀ x : α, 0 ≤ -min (f x) 0) ∧
      (∀ x : α, f x = max (f x) 0 - (-min (f x) 0)) ∧
      (∀ x : α, |f x| = max (f x) 0 + -min (f x) 0) := by
  constructor
  · intro x
    simpa using helperForProposition_8_9_posPart_nonneg f x
  constructor
  · intro x
    simpa using helperForProposition_8_9_negPart_nonneg f x
  constructor
  · intro x
    simpa using helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise f x
  · intro x
    simpa using helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise f x

/- The positive part of an extended-real-valued function, `f⁺ = max (f, 0)`. -/
#check (EReal.positivePart : ∀ {Ω : Type*} (f : Ω → EReal),
   Ω → EReal)

/- The negative part of an extended-real-valued function, `f⁻ = max (-f, 0)`. -/
#check (EReal.negativePart : ∀ {Ω : Type*} (f : Ω → EReal),
   Ω → EReal)

/- Predicate asserting that an extended-real-valued function has finite absolute
Lebesgue integral. -/
#check (MeasureTheory.EReal.HasFiniteAbsIntegral : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal),
   Prop)

/- Definition 8.10 (Lebesgue integral): for a measurable `f : Ω → EReal` with
`∫ |f| dμ < ∞`, define `f⁺ := max (f, 0)`, `f⁻ := max (-f, 0)`, and set
`∫ f dμ := ∫ f⁺ dμ - ∫ f⁻ dμ`. -/
#check (MeasureTheory.EReal.integral : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) (hf_measurable : Measurable f) (hf_abs : MeasureTheory.EReal.HasFiniteAbsIntegral μ f),
   EReal)

/-- Proposition 8.10.1: if `f,g : Ω → ℝ` are absolutely integrable, then for every
`c : ℝ`, `cf` is absolutely integrable and `∫ cf dμ = c ∫ f dμ`. -/
theorem proposition_8_10_1
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (_hg : MeasureTheory.Integrable g μ)
    (c : ℝ) :
    MeasureTheory.Integrable (fun x => c * f x) μ ∧
      (∫ x, c * f x ∂ μ) = c * ∫ x, f x ∂ μ := by
  constructor
  · simpa using hf.const_mul c
  · simpa using MeasureTheory.integral_const_mul c f

/-- Proposition 8.10.2: if `f,g : Ω → ℝ` are absolutely integrable
(equivalently, integrable), then `f + g` is absolutely integrable and
`∫ (f + g) dμ = ∫ f dμ + ∫ g dμ`. -/
theorem proposition_8_10_2
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (fun x => f x + g x) μ ∧
      (∫ x, (f x + g x) ∂ μ) = (∫ x, f x ∂ μ) + (∫ x, g x ∂ μ) := by
  constructor
  · simpa using! hf.add hg
  · simpa using MeasureTheory.integral_add hf hg

/-- Proposition 8.10.3: let `(Ω, 𝒜, μ)` be a measure space and let
`f, g : Ω → ℝ` be absolutely integrable (`∫ |f| dμ < ∞` and `∫ |g| dμ < ∞`).
If `f x ≤ g x` for all `x ∈ Ω`, then `∫ f dμ ≤ ∫ g dμ`. -/
theorem proposition_8_10_3
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
    (hfg : ∀ x : Ω, f x ≤ g x) :
    (∫ x, f x ∂ μ) ≤ (∫ x, g x ∂ μ) := by
  simpa using MeasureTheory.integral_mono hf hg hfg

/-- Proposition 8.10.4: let `(Ω, 𝒜, μ)` be a measure space and let
`f, g : Ω → ℝ` be absolutely integrable (`∫ |f| dμ < ∞` and `∫ |g| dμ < ∞`).
If `f(x) = g(x)` for `μ`-almost every `x ∈ Ω`, then `∫ f dμ = ∫ g dμ`. -/
theorem proposition_8_10_4
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
    (hfg : f =ᵐ[μ] g) :
    (∫ x, f x ∂ μ) = (∫ x, g x ∂ μ) := by
  let _ := hf
  let _ := hg
  simpa using MeasureTheory.integral_congr_ae hfg

/- Helper for Theorem 8.5: the positive-part ENNReal map is bounded by absolute value. -/
#check (EReal.positivePart_toENNReal_le_abs : ∀ (z : EReal),
   (max z 0).toENNReal ≤ EReal.abs z)

/- Helper for Theorem 8.5: the negative-part ENNReal map is bounded by absolute value. -/
#check (EReal.negativePart_toENNReal_le_abs : ∀ (z : EReal),
   (max (-z) 0).toENNReal ≤ EReal.abs z)

/- Helper for Theorem 8.5: decomposition of absolute value into positive and negative ENNReal
parts. -/
#check (EReal.abs_eq_positivePart_add_negativePart : ∀ (z : EReal),
   EReal.abs z = (max z 0).toENNReal + (max (-z) 0).toENNReal)

/- Helper for Theorem 8.5: domination by an integrable bound yields finite absolute integral. -/
#check (MeasureTheory.EReal.HasFiniteAbsIntegral.of_domination : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g : Ω → EReal) (F : Ω → ENNReal)
    (hF_integrable : (∫⁻ x, F x ∂μ) < ⊤)
    (h_dom : ∀ x : Ω, EReal.abs (g x) ≤ (F x : EReal)),
   MeasureTheory.EReal.HasFiniteAbsIntegral μ g)

/-- Theorem 8.5 (Lebesgue dominated convergence theorem): let `Ω ⊆ ℝ^n` be measurable,
let `fₙ : Ω → EReal` be measurable with pointwise limit `f`, and suppose there is a
measurable `F : Ω → [0, ∞]` with finite integral such that `|fₙ x| ≤ F x` for all `x`
and all `n`. Then `f` is measurable, `∫ |f| < ∞`, and `∫ f` is the limit of `∫ fₙ`. -/
theorem lebesgue_dominated_convergence_on_subtype
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω)
    (fSeq : ℕ → Ω → EReal) (f : Ω → EReal)
    (h_measurable : ∀ n : ℕ, Measurable (fSeq n))
    (h_tendsto : ∀ x : Ω, Filter.Tendsto (fun n : ℕ => fSeq n x) Filter.atTop (nhds (f x)))
    (F : Ω → ENNReal) (hF_measurable : Measurable F)
    (hF_integrable :
      (∫⁻ x, F x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) < ⊤)
    (h_dom : ∀ n : ℕ, ∀ x : Ω, EReal.abs (fSeq n x) ≤ (F x : EReal)) :
    ∃ (hf_measurable : Measurable f)
      (hf_abs :
        MeasureTheory.EReal.HasFiniteAbsIntegral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) f)
      (hfSeq_abs : ∀ n : ℕ,
        MeasureTheory.EReal.HasFiniteAbsIntegral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) (fSeq n)),
      Filter.Tendsto
        (fun n : ℕ =>
          MeasureTheory.EReal.integral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)
            (fSeq n) (h_measurable n) (hfSeq_abs n))
        Filter.atTop
        (nhds (MeasureTheory.EReal.integral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)
          f hf_measurable hf_abs)) := by
  exact MeasureTheory.EReal.dominated_convergence
    (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)
    fSeq f h_measurable h_tendsto F hF_measurable hF_integrable h_dom

/-- Definition 8.11 (Upper and lower Lebesgue integrals): let `Ω ⊆ ℝ^n` be measurable and
`f : Ω → ℝ`. The upper integral is the infimum of integrals of absolutely integrable
majorants of `f`, and the lower integral is the supremum of integrals of absolutely
integrable minorants of `f`. -/
noncomputable def upperLowerLebesgueIntegralsOn {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) : EReal × EReal :=
  MeasureTheory.upperLowerIntegrals
    (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) f

/-- Lemma 8.9: let `Ω ⊆ ℝ^n` be measurable and `f : Ω → ℝ`. If the upper and lower
Lebesgue-integral components of `f` are both equal to a finite value `A : ℝ`, then `f` is
integrable (hence absolutely integrable) on the subtype measure, the integral of `f` is `A`,
the upper/lower components for `f` are `A`, and the upper/lower components for `-f` are `-A`.
In particular, the usual integral agrees with both upper and lower components. -/
theorem lemma_8_9
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) (A : ℝ)
    (hUpper : (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal))
    (hLower : (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal)) :
    (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (upperLowerLebesgueIntegralsOn Ω hΩ f).2 ∧
      MeasureTheory.Integrable f
        (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      MeasureTheory.Integrable (fun x => |f x|)
        (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      (∫ x, f x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) = A ∧
      (let Ωneg : Set (Fin n → ℝ) := (fun x => -x) ⁻¹' Ω
       let fneg : Ωneg → ℝ := fun x => f ⟨-x.1, x.2⟩
       (∫ x, fneg x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) = A) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).1 = (-A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).2 = (-A : EReal) := by
  obtain ⟨hfInt, hIntA⟩ := MeasureTheory.integrable_and_integral_eq_of_upperLowerIntegrals_eq
    (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) f A hUpper hLower
  have hNeg := MeasureTheory.upperLowerIntegrals_neg
    (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) f
  refine ⟨hUpper.trans hLower.symm, hfInt, ?_, hIntA, ?_, hUpper, hLower, ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using hfInt.norm
  · exact (MeasureTheory.integral_subtype_comap_neg Ω hΩ f).trans hIntA
  · change (MeasureTheory.upperLowerIntegrals
      (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) (fun x => -f x)).1 = (-A : EReal)
    rw [hNeg.1]
    change -(upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (-A : EReal)
    rw [hLower]
  · change (MeasureTheory.upperLowerIntegrals
      (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) (fun x => -f x)).2 = (-A : EReal)
    rw [hNeg.2]
    change -(upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (-A : EReal)
    rw [hUpper]

/-- Proposition 8.11: if measurable real-valued functions `f` and `g` on `ℝ` are integrable,
satisfy `f x ≤ g x` for all `x`, and have equal integrals, then `f = g` almost everywhere
with respect to Lebesgue measure. -/
theorem ae_eq_of_integrable_le_and_integral_eq_on_real
    (f g : ℝ → ℝ) (hf_measurable : Measurable f) (hg_measurable : Measurable g)
    (hf_integrable : MeasureTheory.Integrable f) (hg_integrable : MeasureTheory.Integrable g)
    (hfg_le : ∀ x : ℝ, f x ≤ g x)
    (h_integral_eq : (∫ x, f x) = ∫ x, g x) :
    f =ᵐ[MeasureTheory.volume] g := by
  let _ := hf_measurable
  let _ := hg_measurable
  have hAeLe : f ≤ᵐ[MeasureTheory.volume] g := Filter.Eventually.of_forall hfg_le
  exact
    (MeasureTheory.integral_eq_iff_of_ae_le hf_integrable hg_integrable hAeLe).1 h_integral_eq

/- Proposition 8.12: defining `fₙ = χ_[n,n+1) - χ_[n+1,n+2)` on `ℝ`, the partial sums
from `n = 1` converge pointwise to `g = χ_[1,2)`, and integration does not commute with
this series:
`∫ (∑_{n=1}^∞ fₙ) dm ≠ ∑_{n=1}^∞ ∫ fₙ dm`. -/
#check (MeasureTheory.telescoping_indicator_series_counterexample :
    let f : ℕ → ℝ → ℝ := fun n x =>
      Set.indicator (Set.Ico (n : ℝ) ((n : ℝ) + 1)) (fun _ => (1 : ℝ)) x -
        Set.indicator (Set.Ico ((n : ℝ) + 1) ((n : ℝ) + 2)) (fun _ => (1 : ℝ)) x
    let g : ℝ → ℝ := fun x => Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) x
    (∀ x : ℝ,
      Filter.Tendsto
        (fun N : ℕ => Finset.sum (Finset.range N) (fun n => f (n + 1) x))
        Filter.atTop
        (nhds (g x))) ∧
      (∫ x, (tsum (fun n : ℕ => f (n + 1) x)) ∂ MeasureTheory.volume) ≠
        tsum (fun n : ℕ => (∫ x, f (n + 1) x ∂ MeasureTheory.volume)))

end Section03
end Chap08
