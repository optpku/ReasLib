module

public import ReasLib.MeasureTheory.Integral.Indicator
public import ReasLib.MeasureTheory.Integral.SimpleMinorant
public import ReasLib.NumberTheory.DiophantineApproximation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

section Chap08
section Section02

/-- Definition 8.5 (Majorization): for functions `f, g : Ω → ℝ`, `f` majorizes `g`
(equivalently, `g` minorizes `f`) iff `∀ x : Ω, f x ≥ g x`. -/
abbrev Majorizes {Ω : Type*} (f g : Ω → ℝ) : Prop :=
  g ≤ f

/-- Integral of a nonnegative function over a set,
encoded via an indicator on the ambient space. -/
noncomputable abbrev integralOver {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (Ω : Set X) (f : X → ENNReal) : ENNReal :=
  MeasureTheory.indicatorLIntegral μ Ω f

/- helperForProposition_8_3_1_integralOver_eq_setLIntegral
Rewrite the indicator-based set integral as a restricted lintegral. -/
#check (MeasureTheory.indicatorLIntegral_eq_setLIntegral :
  ∀ {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (f : X → ENNReal),
    integralOver μ Ω f = ∫⁻ x in Ω, f x ∂μ)

/- helperForProposition_8_3_1_setLIntegral_eq_zero_iff_aeOn
A restricted lintegral vanishes exactly when its measurable integrand vanishes almost everywhere on the measurable set. -/
#check (MeasureTheory.setLIntegral_eq_zero_iff :
  ∀ {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X} {Ω : Set X},
    (hΩ : MeasurableSet Ω) → ∀ {f : X → ENNReal}, (hf : Measurable f) →
      (∫⁻ x in Ω, f x ∂μ = 0) ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0)

/-- The integral over a set is bounded between `0` and `⊤`. -/
lemma helperForProposition_8_3_1_integralOver_nonneg_le_top {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) (f : X → ENNReal) :
    0 ≤ integralOver μ Ω f ∧ integralOver μ Ω f ≤ ⊤ := by
  constructor
  · exact bot_le
  · exact le_top

section
variable {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (f : X → ENNReal)

/- helperForProposition_8_3_1_aeOn_restrict_bridge
Bridge restricted-measure a.e. and ambient a.e.-on-set
formulations. -/
#check (MeasureTheory.ae_restrict_iff' hΩ :
  (∀ᵐ x ∂μ.restrict Ω, f x = 0) ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0)
end

/-- Proposition 8.3.1: for a measurable set `Ω` and measurable `f : X → [0, ∞]`, the
indicator-based integral over `Ω` is in `[0, ∞]`, and it is zero iff `f = 0` for
`μ`-almost every `x ∈ Ω`. -/
theorem proposition_8_3_1 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal} (hf : Measurable f) :
    (0 ≤ integralOver μ Ω f ∧ integralOver μ Ω f ≤ ⊤) ∧
      (integralOver μ Ω f = 0 ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0) := by
  constructor
  · exact helperForProposition_8_3_1_integralOver_nonneg_le_top μ Ω f
  · simpa [MeasureTheory.indicatorLIntegral_eq_setLIntegral
      (μ := μ) (hΩ := hΩ) (f := f)] using
      (MeasureTheory.setLIntegral_eq_zero_iff (μ := μ) (s := Ω) hΩ hf)

/-- Proposition 8.3.2: for a measurable set `Ω` and measurable `f : X → [0, ∞]`,
if `c > 0` then integrating `cf` over `Ω` scales the integral by `c`. -/
theorem proposition_8_3_2 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal} (hf : Measurable f)
    (c : ENNReal) (hc : 0 < c) :
    integralOver μ Ω (fun x => c * f x) = c * integralOver μ Ω f := by
  exact MeasureTheory.indicatorLIntegral_const_mul μ hΩ hf c

/-- Extension by zero from `Ω` to the ambient space. -/
noncomputable abbrev extendByZero {X : Type*} (Ω : Set X) (f : Ω → ENNReal) : X → ENNReal :=
  Function.extend Subtype.val f 0

/-- The extension by zero has the original membership-dependent computation rule. -/
theorem extendByZero_apply {X : Type*} (Ω : Set X) (f : Ω → ENNReal) (x : X) :
    extendByZero Ω f x = (open scoped Classical in if hx : x ∈ Ω then f ⟨x, hx⟩ else 0) := by
  classical
  by_cases hx : x ∈ Ω
  · simpa [extendByZero, hx] using
      (Subtype.val_injective.extend_apply f (0 : X → ENNReal) ⟨x, hx⟩)
  · rw [dif_neg hx]
    exact Function.extend_apply' (f := (Subtype.val : Ω → X)) f (0 : X → ENNReal) x (by
      rintro ⟨a, rfl⟩
      exact hx a.property)

/-- Proposition 8.3.3: if `f, g : Ω → [0, ∞]` are measurable and `f x ≤ g x` for all
`x ∈ Ω`, then the indicator-defined integral over `Ω` is monotone after extending by zero:
`∫_Ω f dμ ≤ ∫_Ω g dμ`. -/
theorem proposition_8_3_3 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f g : Ω → ENNReal} (hf : Measurable f)
    (hg : Measurable g) (hfg : ∀ x : Ω, f x ≤ g x) :
    integralOver μ Ω (extendByZero Ω f) ≤ integralOver μ Ω (extendByZero Ω g) := by
  apply MeasureTheory.indicatorLIntegral_mono μ Ω
  intro x
  classical
  rw [extendByZero_apply, extendByZero_apply]
  by_cases hx : x ∈ Ω
  · simpa [hx] using hfg ⟨x, hx⟩
  · simp [hx]

/- helperForProposition_8_3_4_integralOver_congr_aeOn
Helper for Proposition 8.3.4: a.e.-on-`Ω` equality implies equality of
indicator-defined integrals over `Ω`. -/
#check (MeasureTheory.indicatorLIntegral_congr_aeOn :
  ∀ {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) {u v : X → ENNReal}
    (huv : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x),
    integralOver μ Ω u = integralOver μ Ω v)

/-- Proposition 8.3.4: let `Ω` be measurable and let `f, g : Ω → [0, ∞]` be measurable.
If `f = g` for `μ`-almost every `x ∈ Ω`, then their indicator-defined integrals over `Ω`
are equal. -/
theorem proposition_8_3_4 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f g : Ω → ENNReal} (hf : Measurable f)
    (hg : Measurable g)
    (hfg : ∀ᵐ x ∂μ, x ∈ Ω → extendByZero Ω f x = extendByZero Ω g x) :
    integralOver μ Ω (extendByZero Ω f) = integralOver μ Ω (extendByZero Ω g) := by
  exact MeasureTheory.indicatorLIntegral_congr_aeOn μ Ω hfg

/-- Helper for Proposition 8.3.5: collapsing nested indicators when `Ω' ⊆ Ω`. -/
lemma helperForProposition_8_3_5_indicator_collapse_under_subset {X : Type*}
    {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    Set.indicator Ω (Set.indicator Ω' u) = Set.indicator Ω' u := by
  rw [Set.indicator_indicator, Set.inter_eq_right.mpr hΩ'sub]

/- helperForProposition_8_3_5_integralOver_indicator_eq
Helper for Proposition 8.3.5: rewriting the `Ω'`-integral as an `Ω`-integral of
an indicator-restricted integrand. -/
#check (MeasureTheory.indicatorLIntegral_indicator_of_subset :
  ∀ {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal),
    integralOver μ Ω' u = integralOver μ Ω (Set.indicator Ω' u))

/- helperForProposition_8_3_5_integralOver_mono_subset
Helper for Proposition 8.3.5: monotonicity of `integralOver` under set inclusion. -/
#check (MeasureTheory.indicatorLIntegral_mono_set :
  ∀ {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal),
    integralOver μ Ω' u ≤ integralOver μ Ω u)

/-- Proposition 8.3.5: for measurable `Ω' ⊆ Ω` and measurable `f : Ω → [0, ∞]`,
the integral over `Ω'` equals the integral over `Ω` of `extendByZero Ω f` multiplied by
`χ_{Ω'}`, and this quantity is at most the integral over `Ω` of `extendByZero Ω f`. -/
theorem proposition_8_3_5 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω Ω' : Set X} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω') (hΩ'sub : Ω' ⊆ Ω)
    {f : Ω → ENNReal} (hf : Measurable f) :
    integralOver μ Ω' (extendByZero Ω f) =
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f)) ∧
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f)) ≤
        integralOver μ Ω (extendByZero Ω f) := by
  constructor
  · exact MeasureTheory.indicatorLIntegral_indicator_of_subset μ hΩ'sub (extendByZero Ω f)
  · calc
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f))
          = integralOver μ Ω' (extendByZero Ω f) := by
              symm
              exact
                MeasureTheory.indicatorLIntegral_indicator_of_subset μ hΩ'sub
                  (extendByZero Ω f)
      _ ≤ integralOver μ Ω (extendByZero Ω f) :=
        MeasureTheory.indicatorLIntegral_mono_set μ hΩ'sub (extendByZero Ω f)

/-- A non-negative simple function on `Ω` is a finite sum of non-negative coefficients times
indicators of measurable subsets of `Ω`. -/
abbrev IsNonnegativeSimpleFunctionOn {n : ℕ} (Ω : Set (Fin n → ℝ))
    (s : (Fin n → ℝ) → ENNReal) : Prop :=
  MeasureTheory.IsNNRealSimpleOn Ω s

/-- Integral formula for a represented non-negative simple function. -/
noncomputable def nonnegativeSimpleFunctionIntegral {n : ℕ}
    (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ)) : ENNReal :=
  ∑ k : Fin m, (a k : ENNReal) * MeasureTheory.volume (E k)

section
variable {n : ℕ}
    (Ω : Set (Fin n → ℝ))
    (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ))
    (hE_meas : ∀ k : Fin m, MeasurableSet (E k))
    (hE_sub : ∀ k : Fin m, E k ⊆ Ω)

/- lintegral_eq_nonnegativeSimpleFunctionIntegral
For a represented simple function, integration over `Ω` matches the coefficient-measure sum. -/
#check (MeasureTheory.setLIntegral_sum_mul_indicator MeasureTheory.volume Ω m a E hE_meas hE_sub :
  (∫⁻ x in Ω,
        (∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x)
          ∂MeasureTheory.volume)
      = nonnegativeSimpleFunctionIntegral (n := n) m a E)
end

/-- Supremum over non-negative simple functions bounded above by `f` on `Ω`. -/
noncomputable abbrev lebesgueIntegralNonnegSup {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  MeasureTheory.simpleMinorantLIntegral MeasureTheory.volume Ω f

/-- Definition 8.6 (Lebesgue integral for non-negative functions): define `∫_Ω f dx` by the
restricted Lebesgue integral. -/
noncomputable abbrev lebesgueIntegralNonneg {n : ℕ}
    (Ω : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  ∫⁻ x in Ω, f x ∂MeasureTheory.volume

section
variable {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g)

/- lintegral_add_on_measurableSet_subtype
Lemma 8.5 (Interchange of addition and integration): if `Ω ⊆ ℝ^n` is measurable and
`f, g : Ω → [0, ∞]` are measurable, then integrating `f + g` over `Ω` equals the sum of
the integrals of `f` and `g` over `Ω`. -/
#check (MeasureTheory.lintegral_add_left hf g :
  ∫⁻ x : Ω, (f x + g x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) =
      (∫⁻ x : Ω, f x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) +
        (∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))))
end

section
variable {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    (f : ℕ → Ω → ENNReal) (hf : ∀ k : ℕ, Measurable (f k))

/- lintegral_liminf_le_liminf_lintegral_subtype
Lemma 8.6 (Fatou's lemma): if `Ω ⊆ ℝ^n` is measurable and
`f_n : Ω → [0, ∞]` is measurable for each `n`, then
`∫_Ω liminf_{n→∞} f_n ≤ liminf_{n→∞} ∫_Ω f_n`. -/
#check (MeasureTheory.lintegral_liminf_le hf :
  ∫⁻ x : Ω, Filter.liminf (fun k => f k x) Filter.atTop
      ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) ≤
      Filter.liminf
        (fun k : ℕ =>
          ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))))
        Filter.atTop)
end

section
variable {n : ℕ}
    {Ω : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ENNReal}
    (hs : IsNonnegativeSimpleFunctionOn Ω s)

/- isNonnegativeSimpleFunctionOn_eq_zero_outside
A non-negative simple function on `Ω` vanishes outside `Ω`. -/
#check (MeasureTheory.IsNNRealSimpleOn.eq_zero_of_notMem hs :
  ∀ x ∉ Ω, s x = 0)
end

section
variable {n : ℕ}
    {Ω t : Set (Fin n → ℝ)} (ht : MeasurableSet t) (htΩ : t ⊆ Ω)
    (φ : MeasureTheory.SimpleFunc (Fin n → ℝ) NNReal)

/- isNonnegativeSimpleFunctionOn_of_restricted_nnreal_simpleFunc
Restricting an `NNReal` simple function to measurable `t ⊆ Ω` yields an admissible
non-negative simple function on `Ω` after coercion to `ENNReal`. -/
#check (MeasureTheory.SimpleFunc.isNNRealSimpleOn_restrict ht htΩ φ :
  IsNonnegativeSimpleFunctionOn Ω
      (fun x => ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x))
end

section
variable {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal)
    (hΩ : MeasureTheory.NullMeasurableSet Ω MeasureTheory.volume)
    (hf : AEMeasurable f (MeasureTheory.volume.restrict Ω))

/- lebesgueIntegralNonneg_eq_iSup_simple
Under measurability assumptions on `Ω` and `f`, the restricted lintegral agrees with the
supremum over non-negative simple functions bounded by `f` on `Ω`. -/
#check (MeasureTheory.setLIntegral_eq_simpleMinorantLIntegral MeasureTheory.volume Ω f hΩ hf :
  lebesgueIntegralNonneg Ω f = lebesgueIntegralNonnegSup Ω f)
end

/-- Helper for Theorem 8.1: rewrite `lebesgueIntegralNonneg` as a subtype-domain integral. -/
lemma helperForTheorem_8_1_subtypeIntegral_repr {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : MeasurableSet Ω) (g : (Fin n → ℝ) → ENNReal) :
    lebesgueIntegralNonneg Ω g
      = ∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  unfold lebesgueIntegralNonneg
  symm
  simpa using MeasureTheory.lintegral_subtype_comap
    (μ := MeasureTheory.volume) (s := Ω) hΩ g

section
variable {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x))

/- helperForTheorem_8_1_subtypePointwiseMonotone
Pointwise monotonicity on Ω is monotonicity of the restricted function family. -/
#check (Monotone.of_apply₂ (fun x : Ω => hmono x.1 x.2) :
  Monotone (fun k => fun x : Ω => f k x))
end

section
variable {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hf_meas : ∀ n, Measurable (fun x : Ω => f n x))
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x))

/- helperForTheorem_8_1_subtype_mct_identity
Helper for Theorem 8.1: subtype-domain monotone convergence identity. -/
#check (MeasureTheory.lintegral_iSup hf_meas (Monotone.of_apply₂ (fun x : Ω => hmono x.1 x.2)) :
  ∫⁻ x : Ω, (⨆ k, f k x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) =
      ⨆ k, ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))))
end

/-- Theorem 8.1 (Lebesgue monotone convergence theorem): if `Ω ⊆ ℝ^n` is measurable and
`f : ℕ → (Fin n → ℝ) → ENNReal` is pointwise monotone on `Ω` (so `f 0, f 1, ...` models
`f₁, f₂, ...`), then the restricted integrals are monotone and
`∫_Ω (⨆ n, f n) = ⨆ n, ∫_Ω f n`. -/
theorem lebesgue_monotone_convergence {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : MeasurableSet Ω) (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hf_meas : ∀ n, Measurable (fun x : Ω => f n x))
    (hmono : ∀ x ∈ Ω, Monotone (fun n => f n x)) :
    (0 ≤ lebesgueIntegralNonneg Ω (f 0) ∧
      Monotone (fun n => lebesgueIntegralNonneg Ω (f n))) ∧
      lebesgueIntegralNonneg Ω (fun x => ⨆ n, f n x) =
        ⨆ n, lebesgueIntegralNonneg Ω (f n) := by
  have hnonneg : 0 ≤ lebesgueIntegralNonneg Ω (f 0) := by
    exact bot_le
  have hmonoSubtypeIntegral :
      Monotone
        (fun k =>
          ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) :=
    fun i j hij => MeasureTheory.lintegral_mono (fun x : Ω => hmono x.1 x.2 hij)
  have hmonoIntegral : Monotone (fun n => lebesgueIntegralNonneg Ω (f n)) := by
    intro i j hij
    calc
      lebesgueIntegralNonneg Ω (f i)
          = ∫⁻ x : Ω, f i x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) :=
            helperForTheorem_8_1_subtypeIntegral_repr hΩ (f i)
      _ ≤ ∫⁻ x : Ω, f j x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) :=
            hmonoSubtypeIntegral hij
      _ = lebesgueIntegralNonneg Ω (f j) := by
            symm
            exact helperForTheorem_8_1_subtypeIntegral_repr hΩ (f j)
  have hMCTSubtype :
      ∫⁻ x : Ω, (⨆ k, f k x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) =
        ⨆ k, ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) :=
    MeasureTheory.lintegral_iSup hf_meas (Monotone.of_apply₂ (fun x : Ω => hmono x.1 x.2))
  constructor
  · exact ⟨hnonneg, hmonoIntegral⟩
  · calc
      lebesgueIntegralNonneg Ω (fun x => ⨆ n, f n x)
          = ∫⁻ x : Ω, (⨆ k, f k x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) :=
            helperForTheorem_8_1_subtypeIntegral_repr hΩ (fun x => ⨆ n, f n x)
      _ = ⨆ k, ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) :=
            hMCTSubtype
      _ = ⨆ n, lebesgueIntegralNonneg Ω (f n) := by
            refine iSup_congr ?_
            intro k
            symm
            exact helperForTheorem_8_1_subtypeIntegral_repr hΩ (f k)

section
variable {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1)))

/- helperForTheorem_8_2_tsum_measurable
Helper for Theorem 8.2: the shifted pointwise series is measurable. -/
#check (Measurable.ennreal_tsum hg :
  Measurable (fun x : Ω => ∑' k : ℕ, g (k + 1) x))
end

section
variable {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1)))

/- helperForTheorem_8_2_lintegral_tsum
Helper for Theorem 8.2: lintegral of the shifted series equals the series of lintegrals. -/
#check (MeasureTheory.lintegral_tsum (fun k => (hg k).aemeasurable) :
  (∫⁻ x : Ω, (∑' k : ℕ, g (k + 1) x)
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) =
      ∑' k : ℕ, ∫⁻ x : Ω, g (k + 1) x
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))))
end

/-- Theorem 8.2: for a measurable set `Ω ⊆ ℝ^n` and measurable
`g_n : Ω → [0,∞]`, define `G(x) = ∑' n, g (n + 1) x` (series indexed by `n ≥ 1`).
Then `G` is measurable and integrating `G` over `Ω` equals the sum of the integrals
of the `g_n`, with values in `[0,∞]`. -/
theorem lintegral_tsum_subtype_eq_tsum_lintegral_subtype
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    (g : ℕ → Ω → ENNReal) (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    Measurable (fun x : Ω => ∑' k : ℕ, g (k + 1) x) ∧
      (∫⁻ x : Ω, (∑' k : ℕ, g (k + 1) x)
          ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) =
        ∑' k : ℕ, ∫⁻ x : Ω, g (k + 1) x
          ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  constructor
  · exact Measurable.ennreal_tsum hg
  · exact MeasureTheory.lintegral_tsum (fun k => (hg k).aemeasurable)

/-- Proposition 8.4: for a measure space `(Ω, 𝓕, μ)` and a measurable function
`f : Ω → [0, +∞]`, if `∫⁻ ω, f ω ∂μ < +∞`, then `f ω < +∞` for `μ`-almost every `ω`. -/
theorem proposition_8_4_ae_lt_top_of_lintegral_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {f : Ω → ENNReal}
    (hf : Measurable f) (hfin : (∫⁻ ω, f ω ∂μ) < ⊤) :
    ∀ᵐ ω ∂μ, f ω < ⊤ := by
  simpa using MeasureTheory.ae_lt_top hf hfin.ne

/-- Lemma 8.7: if `Ω ⊆ ℝ^n` is measurable and `f : Ω → [0, +∞]` is measurable with
`∫_Ω f dx < +∞`, then `f x < +∞` for almost every `x ∈ Ω`
(equivalently, `|{x ∈ Ω : f x = +∞}| = 0`). -/
theorem lemma_8_7_ae_lt_top_on_measurable_set
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω) {f : Ω → ENNReal}
    (hf : Measurable f)
    (hfin :
      (∫⁻ x : Ω, f x
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) < ⊤) :
    ∀ᵐ x : Ω ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))), f x < ⊤ := by
  exact proposition_8_4_ae_lt_top_of_lintegral_lt_top
    (μ := MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) hf hfin

/-- Proposition 8.5: if `Ω ⊆ ℝ^n` is measurable and `f, g : Ω → [0,+∞]` are measurable,
then `∫ (f + g) ≥ ∫ f + ∫ g` over `Ω` (with respect to Lebesgue measure on the subtype). -/
theorem proposition_8_5_lintegral_add_ge
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : Ω, (f x + g x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) ≥
      (∫⁻ x : Ω, f x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) +
        (∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) := by
  exact le_of_eq (MeasureTheory.lintegral_add_left hf g).symm

/-- Lemma 8.8 (Borel--Cantelli): for measurable sets `Ω₁, Ω₂, ... ⊆ ℝ^n`, if
`∑' k, volume (Ω k) < ∞`, then the limsup set
`⋂ N, ⋃ k ≥ N, Ω k` has Lebesgue measure zero. -/
theorem lemma_8_8_borel_cantelli
    {n : ℕ} (Ω : ℕ → Set (Fin n → ℝ))
    (hmeas : ∀ k : ℕ, MeasurableSet (Ω k))
    (hsum : (∑' k : ℕ, MeasureTheory.volume (Ω k)) < ⊤) :
    MeasureTheory.volume (⋂ N : ℕ, ⋃ k ≥ N, Ω k) = 0 := by
  let _ := hmeas
  simpa [Filter.limsup_eq_iInf_iSup_of_nat] using
    (MeasureTheory.measure_limsup_atTop_eq_zero (μ := MeasureTheory.volume) (s := Ω) hsum.ne)

/-- Helper for Proposition 8.6: the fixed-exponent Liouville set has measure zero when
`p > 2`. -/
lemma helperForProposition_8_6_volume_setOf_liouvilleWith_zero
    {p : ℝ} (hp : 2 < p) :
    MeasureTheory.volume {x : ℝ | LiouvilleWith p x} = 0 := by
  exact Real.volume_setOf_liouvilleWith_eq_zero hp

/- proposition_8_6_measure_zero_of_infinitely_many_rational_approximations
Proposition 8.6: let `p > 2` and `c > 0`, and define
`E = {x ∈ [0,1] : |x - a / q| ≤ c / q^p for infinitely many positive integer pairs (a,q)}`.
Then `E` has Lebesgue measure zero. -/
#check (Real.volume_infinite_rationalApproximation_pairs_eq_zero :
  ∀ {p c : ℝ} (hp : 2 < p) (hc : 0 < c),
    MeasureTheory.volume
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
          Set.Infinite
            {aq : ℕ × ℕ |
              0 < aq.1 ∧ 0 < aq.2 ∧
                |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}} = 0)

/-- Helper for Theorem 8.3: `x` has a uniform Diophantine lower bound with exponent `τ`
over positive natural denominators. -/
abbrev helperForTheorem_8_3_diophantineExponent (τ : ℝ) (x : ℝ) : Prop :=
  Real.HasDiophantineExponent τ x

/-- Helper for Theorem 8.3: increasing the exponent preserves the Diophantine lower-bound
property. -/
lemma helperForTheorem_8_3_monotone_in_exponent
    {τ τ' x : ℝ} (hτ : τ ≤ τ') :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent τ' x := by
  exact Real.HasDiophantineExponent.mono hτ

/- helperForTheorem_8_3_diophantineExponent_iff_denominator_ne_zero
Helper for Theorem 8.3: for natural denominators, the side condition `0 < q` is
equivalent to `q ≠ 0` in the Diophantine exponent formulation. -/
#check (Real.hasDiophantineExponent_iff_ne_zero :
  ∀ {τ x : ℝ},
    helperForTheorem_8_3_diophantineExponent τ x ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, q ≠ 0 →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ)

/- helperForTheorem_8_3_diophantineExponent_strict_of_non_strict
Helper for Theorem 8.3: a non-strict Diophantine lower bound can be upgraded to a
strict lower bound by shrinking the constant. -/
#check (Real.HasDiophantineExponent.exists_strict_bound :
  ∀ {τ x : ℝ},
    helperForTheorem_8_3_diophantineExponent τ x →
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| > c / (q : ℝ) ^ τ)

/-- Definition 8.7: a real number `x` is diophantine if there exist constants
`p > 0` and `C > 0` such that `|x - a/q| > C / |q|^p` for every nonzero integer
`q` and every integer `a`. -/
abbrev IsDiophantineReal (x : ℝ) : Prop :=
  Real.IsDiophantine x

/- helperForTheorem_8_3_isDiophantineReal_iff_exists_non_strict_parameters
Helper for Theorem 8.3: `IsDiophantineReal` is equivalent to the existence of
positive-parameter non-strict integer-denominator Diophantine bounds. -/
#check (Real.isDiophantine_iff_exists_non_strict_bound :
  ∀ {x : ℝ},
    IsDiophantineReal x ↔
      ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
        ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
          |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p)

/-- Helper for Theorem 8.3: a natural-denominator Diophantine lower bound at an exponent
strictly greater than `1` implies `IsDiophantineReal`. -/
lemma helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one
    {x τ : ℝ} (hτ : 1 < τ)
    (hx : helperForTheorem_8_3_diophantineExponent τ x) :
    IsDiophantineReal x := by
  exact Real.isDiophantine_iff_exists_positive_exponent.mpr ⟨τ, by linarith, hx⟩

/- helperForTheorem_8_3_isDiophantineReal_iff_exists_positive_exponent
Helper for Theorem 8.3: the integer-denominator and positive-natural-denominator
Diophantine formulations are equivalent. -/
#check (Real.isDiophantine_iff_exists_positive_exponent :
  ∀ {x : ℝ},
    IsDiophantineReal x ↔
      ∃ τ : ℝ, 0 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x)

/- helperForTheorem_8_3_exists_exponent_with_diophantineExponent_of_IsDiophantineReal
The implementation formerly named exists_exponent_of_isDiophantineReal is consolidated into
Real.isDiophantine_iff_exists_positive_exponent. -/

/- helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one
Helper for Theorem 8.3: `IsDiophantineReal` is equivalent to existence of a
natural-denominator Diophantine lower bound at an exponent `> 1`. -/
#check (Real.isDiophantine_iff_exists_exponent_gt_one :
  ∀ {x : ℝ},
    IsDiophantineReal x ↔
      ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x)

/-- Helper for Theorem 8.3: almost-everywhere `IsDiophantineReal` is equivalent to
almost-everywhere existence of an exponent `τ > 1` with the natural-denominator
Diophantine lower bound. -/
lemma helperForTheorem_8_3_ae_isDiophantineReal_iff_ae_exists_exponent_gt_one
    : (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) ↔
        (∀ᵐ x : ℝ ∂MeasureTheory.volume,
          ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x) := by
  constructor
  · intro hae
    filter_upwards [hae] with x hx
    exact Real.isDiophantine_iff_exists_exponent_gt_one.mp hx
  · intro hae
    filter_upwards [hae] with x hx
    exact Real.isDiophantine_iff_exists_exponent_gt_one.mpr hx

/- helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one_and_constant -/
/-- Helper for Theorem 8.3: `IsDiophantineReal` is equivalent to the existence of an
exponent `τ > 1` and a constant `c > 0` giving the natural-denominator lower bound. -/
lemma isDiophantineReal_iff_exists_exponent_gt_one_and_constant
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ c : ℝ, 1 < τ ∧ 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  constructor
  · intro hx
    rcases Real.isDiophantine_iff_exists_exponent_gt_one.mp hx with
      ⟨τ, hτ, hτbound⟩
    rcases hτbound with ⟨c, hc, hbound⟩
    exact ⟨τ, c, hτ, hc, hbound⟩
  · intro hx
    rcases hx with ⟨τ, c, hτ, hc, hbound⟩
    have hτbound : helperForTheorem_8_3_diophantineExponent τ x := by
      exact ⟨c, hc, hbound⟩
    exact helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one hτ hτbound

/- helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero -/
/-- Helper for Theorem 8.3: `IsDiophantineReal` is equivalent to an exponent `τ > 1` and
a constant `c > 0` with the lower bound quantified over all nonzero natural denominators. -/
lemma isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ c : ℝ, 1 < τ ∧ 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, q ≠ 0 →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  constructor
  · intro hx
    rcases Real.isDiophantine_iff_exists_exponent_gt_one.mp hx with
      ⟨τ, hτ, hτbound⟩
    rcases Real.hasDiophantineExponent_iff_ne_zero.mp hτbound with
      ⟨c, hc, hbound⟩
    exact ⟨τ, c, hτ, hc, hbound⟩
  · intro hx
    rcases hx with ⟨τ, c, hτ, hc, hbound⟩
    have hτbound : helperForTheorem_8_3_diophantineExponent τ x := by
      exact Real.hasDiophantineExponent_iff_ne_zero.mpr
        ⟨c, hc, hbound⟩
    exact helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one hτ hτbound

section
variable {τ : ℝ}

/- helperForTheorem_8_3_ae_iff_volume_complement_zero
Helper for Theorem 8.3: for Lebesgue measure on `ℝ`, an almost-everywhere
Diophantine lower bound is equivalent to the complement having measure zero. -/
#check (MeasureTheory.ae_iff :
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) ↔
      MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0)
end

/-- Helper for Theorem 8.3: measure-zero complement implies the almost-everywhere
Diophantine lower bound formulation. -/
lemma helperForTheorem_8_3_ae_of_volume_complement_zero
    {τ : ℝ}
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x := by
  exact MeasureTheory.ae_iff.mpr hnull

end Section02
end Chap08
