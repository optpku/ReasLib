module

public import ReasLib.Analysis.Calculus.DerivativeSign
public import ReasLib.Analysis.Calculus.EndpointDerivative
public import ReasLib.Analysis.Calculus.Darboux
public import ReasLib.Analysis.SpecialFunctions.OscillatorySquared
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

open Set Filter
open scoped Topology

section Chap04
section Section02

/-- Definition 4.2.1: A function `f : S → ℝ` has a relative maximum at `c ∈ S`
if some `δ > 0` satisfies `f x ≤ f c` whenever `x ∈ S` and `|x - c| < δ`.
The notion of relative minimum reverses the inequality. -/
public def RelativeMaxOn (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f x ≤ f c

public def RelativeMinOn (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f c ≤ f x

/-- The relative maximum defined via punctured-`δ` neighborhoods matches
`IsLocalMaxOn` from mathlib. -/
public lemma relativeMaxOn_iff_isLocalMaxOn {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    RelativeMaxOn S f c ↔ IsLocalMaxOn f S c := by
  constructor
  · rintro ⟨δ, hδpos, hδ⟩
    have hsubset : Metric.ball c δ ∩ S ⊆ {x | f x ≤ f c} := by
      intro x hx
      have hxlt : |x - c| < δ := by
        have hdist : dist x c < δ := hx.1
        simpa [Real.dist_eq] using hdist
      exact hδ hx.2 hxlt
    have hmem : {x | f x ≤ f c} ∈ 𝓝[S] c :=
      (Metric.mem_nhdsWithin_iff).2 ⟨δ, hδpos, hsubset⟩
    simpa [IsLocalMaxOn, IsMaxFilter] using! hmem
  · intro hloc
    have hmem : {x | f x ≤ f c} ∈ 𝓝[S] c := by
      simpa [IsLocalMaxOn, IsMaxFilter] using! hloc
    rcases (Metric.mem_nhdsWithin_iff).1 hmem with ⟨δ, hδpos, hsubset⟩
    refine ⟨δ, hδpos, ?_⟩
    intro x hx hxlt
    have hxball : x ∈ Metric.ball c δ := by
      have hdist : dist x c < δ := by simpa [Real.dist_eq] using hxlt
      simpa using hdist
    exact hsubset ⟨hxball, hx⟩

/-- The relative minimum defined via punctured-`δ` neighborhoods matches
`IsLocalMinOn` from mathlib. -/
public lemma relativeMinOn_iff_isLocalMinOn {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    RelativeMinOn S f c ↔ IsLocalMinOn f S c := by
  constructor
  · rintro ⟨δ, hδpos, hδ⟩
    have hsubset : Metric.ball c δ ∩ S ⊆ {x | f c ≤ f x} := by
      intro x hx
      have hxlt : |x - c| < δ := by
        have hdist : dist x c < δ := hx.1
        simpa [Real.dist_eq] using hdist
      exact hδ hx.2 hxlt
    have hmem : {x | f c ≤ f x} ∈ 𝓝[S] c :=
      (Metric.mem_nhdsWithin_iff).2 ⟨δ, hδpos, hsubset⟩
    simpa [IsLocalMinOn, IsMinFilter] using! hmem
  · intro hloc
    have hmem : {x | f c ≤ f x} ∈ 𝓝[S] c := by
      simpa [IsLocalMinOn, IsMinFilter] using! hloc
    rcases (Metric.mem_nhdsWithin_iff).1 hmem with ⟨δ, hδpos, hsubset⟩
    refine ⟨δ, hδpos, ?_⟩
    intro x hx hxlt
    have hxball : x ∈ Metric.ball c δ := by
      have hdist : dist x c < δ := by simpa [Real.dist_eq] using hxlt
      simpa using hdist
    exact hsubset ⟨hxball, hx⟩

/-- Lemma 4.2.2: If `f : (a, b) → ℝ` is differentiable at `c ∈ (a, b)`
and has a relative minimum or maximum at `c`, then `deriv f c = 0`. -/
public lemma deriv_eq_zero_of_relative_extremum
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hf : DifferentiableAt ℝ f c)
    (hExt : RelativeMaxOn (Set.Ioo a b) f c ∨ RelativeMinOn (Set.Ioo a b) f c) :
    deriv f c = 0 := by
  have hloc :
      IsLocalMaxOn f (Set.Ioo a b) c ∨ IsLocalMinOn f (Set.Ioo a b) c := by
    cases hExt with
    | inl hmax =>
        left
        exact (relativeMaxOn_iff_isLocalMaxOn).1 hmax
    | inr hmin =>
        right
        exact (relativeMinOn_iff_isLocalMinOn).1 hmin
  have hopen : Set.Ioo a b ∈ 𝓝 c := isOpen_Ioo.mem_nhds hc
  cases hloc with
  | inl hmax =>
      have hLocal : IsLocalMax f c := hmax.isLocalMax hopen
      simpa using hLocal.hasDerivAt_eq_zero hf.hasDerivAt
  | inr hmin =>
      have hLocal : IsLocalMin f c := hmin.isLocalMin hopen
      simpa using hLocal.hasDerivAt_eq_zero hf.hasDerivAt

/- Theorem 4.2.3 (Rolle): If `f : [a, b] → ℝ` is continuous on the closed
interval, differentiable on the open interval, and satisfies `f a = f b`,
then there exists some `c ∈ (a, b)` with `deriv f c = 0`. -/
#check (exists_hasDerivAt_eq_zero : ∀ {f f' : ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (_hfc : ContinuousOn f (Set.Icc a b)) (_hfI : f a = f b)
    (_hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x),
    ∃ c ∈ Set.Ioo a b, f' c = 0)

example
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hend : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  exact exists_hasDerivAt_eq_zero h₁ hcont hend fun x hx =>
    (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

/- Theorem 4.2.4 (Mean value theorem): If `f : [a, b] → ℝ` is continuous on
the closed interval and differentiable on the open interval, then some
`c ∈ (a, b)` satisfies `f b - f a = deriv f c * (b - a)`. -/
#check (exists_deriv_eq_slope : ∀ (f : ℝ → ℝ) {a b : ℝ} (_hab : a < b)
    (_hfc : ContinuousOn f (Set.Icc a b)) (_hfd : DifferentiableOn ℝ f (Set.Ioo a b)),
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a))

example
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, f b - f a = deriv f c * (b - a) := by
  obtain ⟨c, hc, hsec⟩ := exists_deriv_eq_slope f h₁ hcont hdiff
  exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr h₁.ne')).mp hsec).symm⟩

/- Theorem 4.2.5 (Cauchy's mean value theorem): If `f, φ : [a, b] → ℝ` are
continuous on the closed interval and differentiable on the open interval,
then some `c ∈ (a, b)` satisfies
`(f b - f a) * deriv φ c = deriv f c * (φ b - φ a)`. -/
#check (exists_ratio_deriv_eq_ratio_slope : ∀ (f : ℝ → ℝ) {a b : ℝ} (_hab : a < b)
    (_hfc : ContinuousOn f (Set.Icc a b)) (_hfd : DifferentiableOn ℝ f (Set.Ioo a b))
    (g : ℝ → ℝ) (_hgc : ContinuousOn g (Set.Icc a b))
    (_hgd : DifferentiableOn ℝ g (Set.Ioo a b)),
    ∃ c ∈ Set.Ioo a b, (g b - g a) * deriv f c = (f b - f a) * deriv g c)

example
    {f φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont_f : ContinuousOn f (Set.Icc a b))
    (hcont_φ : ContinuousOn φ (Set.Icc a b))
    (hdiff_f : DifferentiableOn ℝ f (Set.Ioo a b))
    (hdiff_φ : DifferentiableOn ℝ φ (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      (f b - f a) * deriv φ c = deriv f c * (φ b - φ a) := by
  obtain ⟨c, hc, hsec⟩ :=
    exists_ratio_deriv_eq_ratio_slope f hab hcont_f hdiff_f φ hcont_φ hdiff_φ
  exact ⟨c, hc, by simpa [mul_comm] using hsec.symm⟩

/- Proposition 4.2.6: If `I` is an interval and `f : I → ℝ` is differentiable
with `deriv f x = 0` for every `x ∈ I`, then `f` is constant on `I`. -/
#check (Set.OrdConnected.eq_of_deriv_eq_zero : ∀ {I : Set ℝ} (_hI : Set.OrdConnected I) {f : ℝ → ℝ}
    (_hdiff : DifferentiableOn ℝ f I) (_hderiv : ∀ x ∈ I, deriv f x = 0),
    ∀ {x y}, x ∈ I → y ∈ I → f x = f y)

/- Proposition 4.2.7: For a differentiable real function on a nondegenerate
interval, the derivative is nonnegative everywhere exactly when the function is
increasing, and nonpositive everywhere exactly when the function is decreasing. -/
#check (Set.OrdConnected.monotoneOn_iff_deriv_nonneg : ∀ {I : Set ℝ} (_hI : Set.OrdConnected I)
    (_hInt : (interior I).Nonempty) {f : ℝ → ℝ} (_hdiff : DifferentiableOn ℝ f I),
    (MonotoneOn f I ↔ ∀ x ∈ I, 0 ≤ deriv f x))

#check (Set.OrdConnected.antitoneOn_iff_deriv_nonpos : ∀ {I : Set ℝ} (_hI : Set.OrdConnected I)
    (_hInt : (interior I).Nonempty) {f : ℝ → ℝ} (_hdiff : DifferentiableOn ℝ f I),
    (AntitoneOn f I ↔ ∀ x ∈ I, deriv f x ≤ 0))

/- Proposition 4.2.8:
* (i) If `I` is an interval and `f : I → ℝ` is differentiable with
  `deriv f x > 0` for every `x ∈ I`, then `f` is strictly increasing.
* (ii) If `I` is an interval and `f : I → ℝ` is differentiable with
  `deriv f x < 0` for every `x ∈ I`, then `f` is strictly decreasing. -/
#check (strictMonoOn_of_deriv_pos : ∀ {D : Set ℝ} (_hD : Convex ℝ D) {f : ℝ → ℝ}
    (_hf : ContinuousOn f D) (_hf' : ∀ x ∈ interior D, 0 < deriv f x), StrictMonoOn f D)

example {I : Set ℝ} (hI : Set.OrdConnected I)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I)
    (hpos : ∀ x ∈ I, 0 < deriv f x) :
    StrictMonoOn f I := by
  have hpos_int : ∀ x ∈ interior I, 0 < deriv f x := fun x hx =>
    hpos x (interior_subset hx)
  have hcont : ContinuousOn f I := hdiff.continuousOn
  exact strictMonoOn_of_deriv_pos hI.convex hcont hpos_int

#check (strictAntiOn_of_deriv_neg : ∀ {D : Set ℝ} (_hD : Convex ℝ D) {f : ℝ → ℝ}
    (_hf : ContinuousOn f D) (_hf' : ∀ x ∈ interior D, deriv f x < 0), StrictAntiOn f D)

example {I : Set ℝ} (hI : Set.OrdConnected I)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I)
    (hneg : ∀ x ∈ I, deriv f x < 0) :
    StrictAntiOn f I := by
  have hneg_int : ∀ x ∈ interior I, deriv f x < 0 := fun x hx =>
    hneg x (interior_subset hx)
  have hcont : ContinuousOn f I := hdiff.continuousOn
  exact strictAntiOn_of_deriv_neg hI.convex hcont hneg_int

#check (antitoneOn_of_deriv_nonpos : ∀ {D : Set ℝ} (_hD : Convex ℝ D) {f : ℝ → ℝ}
    (_hf : ContinuousOn f D) (_hf' : DifferentiableOn ℝ f (interior D))
    (_hf'_nonpos : ∀ x ∈ interior D, deriv f x ≤ 0), AntitoneOn f D)

example {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, deriv f z ≤ 0) :
    f y ≤ f x := by
  have hant : AntitoneOn f (Set.Icc x y) :=
    antitoneOn_of_deriv_nonpos (convex_Icc x y) hcont
      (by simpa only [interior_Icc] using hdiff)
      (by simpa only [interior_Icc] using hderiv)
  exact hant ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.le

#check (monotoneOn_of_deriv_nonneg : ∀ {D : Set ℝ} (_hD : Convex ℝ D) {f : ℝ → ℝ}
    (_hf : ContinuousOn f D) (_hf' : DifferentiableOn ℝ f (interior D))
    (_hf'_nonneg : ∀ x ∈ interior D, 0 ≤ deriv f x), MonotoneOn f D)

example {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, 0 ≤ deriv f z) :
    f x ≤ f y := by
  have hmono : MonotoneOn f (Set.Icc x y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont
      (by simpa only [interior_Icc] using hdiff)
      (by simpa only [interior_Icc] using hderiv)
  exact hmono ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.le

/- Proposition 4.2.9: Let `f : (a, b) → ℝ` be continuous, let `c ∈ (a, b)`,
and assume `f` is differentiable on `(a, c)` and `(c, b)`.
* (i) If `deriv f x ≤ 0` for `x ∈ (a, c)` and `deriv f x ≥ 0` for `x ∈ (c, b)`,
then `f` has an absolute minimum at `c`.
* (ii) If `deriv f x ≥ 0` for `x ∈ (a, c)` and `deriv f x ≤ 0` for `x ∈ (c, b)`,
then `f` has an absolute maximum at `c`. -/
#check (isMinOn_Ioo_of_deriv : ∀ {f : ℝ → ℝ} {a b c : ℝ} (_h : ContinuousAt f b)
    (_hd₀ : DifferentiableOn ℝ f (Set.Ioo a b)) (_hd₁ : DifferentiableOn ℝ f (Set.Ioo b c))
    (_h₀ : ∀ x ∈ Set.Ioo a b, deriv f x ≤ 0) (_h₁ : ∀ x ∈ Set.Ioo b c, 0 ≤ deriv f x),
    IsMinOn f (Set.Ioo a c) b)

example
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hle : ∀ x ∈ Set.Ioo a c, deriv f x ≤ 0)
    (hge : ∀ x ∈ Set.Ioo c b, 0 ≤ deriv f x) :
    IsMinOn f (Set.Ioo a b) c := by
  exact isMinOn_Ioo_of_deriv (hcont.continuousAt (isOpen_Ioo.mem_nhds hc))
    hdiff₁ hdiff₂ hle hge

#check (isMaxOn_Ioo_of_deriv : ∀ {f : ℝ → ℝ} {a b c : ℝ} (_h : ContinuousAt f b)
    (_hd₀ : DifferentiableOn ℝ f (Set.Ioo a b)) (_hd₁ : DifferentiableOn ℝ f (Set.Ioo b c))
    (_h₀ : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x) (_h₁ : ∀ x ∈ Set.Ioo b c, deriv f x ≤ 0),
    IsMaxOn f (Set.Ioo a c) b)

example
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hge : ∀ x ∈ Set.Ioo a c, 0 ≤ deriv f x)
    (hle : ∀ x ∈ Set.Ioo c b, deriv f x ≤ 0) :
    IsMaxOn f (Set.Ioo a b) c := by
  exact isMaxOn_Ioo_of_deriv (hcont.continuousAt (isOpen_Ioo.mem_nhds hc))
    hdiff₁ hdiff₂ hge hle

/- Proposition 4.2.10:
* (i) If `f : [a, b) → ℝ` is continuous, differentiable on `(a, b)`, and
  `lim_{x → a} f' x = L`, then `f` is differentiable at `a` with `deriv f a = L`.
* (ii) If `f : (a, b] → ℝ` is continuous, differentiable on `(a, b)`, and
  `lim_{x → b} f' x = L`, then `f` is differentiable at `b` with `deriv f b = L`. -/
#check (deriv_at_left_endpoint_of_tendsto : ∀ {f : ℝ → ℝ} {a b L : ℝ} (_hab : a < b)
    (_hcont : ContinuousOn f (Set.Icc a b))
    (_hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (_hlim : Tendsto (fun x => deriv f x) (𝓝[>] a) (𝓝 L)),
    DifferentiableWithinAt ℝ f (Set.Icc a b) a ∧
      derivWithin f (Set.Icc a b) a = L)

#check (deriv_at_right_endpoint_of_tendsto : ∀ {f : ℝ → ℝ} {a b L : ℝ} (_hab : a < b)
    (_hcont : ContinuousOn f (Set.Icc a b))
    (_hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (_hlim : Tendsto (fun x => deriv f x) (𝓝[<] b) (𝓝 L)),
    DifferentiableWithinAt ℝ f (Set.Icc a b) b ∧
      derivWithin f (Set.Icc a b) b = L)

/- The derivative within the closed interval at the left endpoint equals the usual
derivative when `f` is differentiable there. -/
#check (DifferentiableAt.derivWithin : ∀ {f : ℝ → ℝ} {x : ℝ} {s : Set ℝ} (_h : DifferentiableAt ℝ f x)
    (_hxs : UniqueDiffWithinAt ℝ s x), derivWithin f s x = deriv f x)

example {f : ℝ → ℝ} {a b : ℝ}
    (hfa : DifferentiableAt ℝ f a) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) a = deriv f a := by
  exact hfa.derivWithin ((uniqueDiffOn_Icc h₁) _ ⟨le_rfl, h₁.le⟩)

/- The derivative within the closed interval at the right endpoint equals the usual
derivative when `f` is differentiable there. -/
#check (DifferentiableAt.derivWithin : ∀ {f : ℝ → ℝ} {x : ℝ} {s : Set ℝ} (_h : DifferentiableAt ℝ f x)
    (_hxs : UniqueDiffWithinAt ℝ s x), derivWithin f s x = deriv f x)

example {f : ℝ → ℝ} {a b : ℝ}
    (hfb : DifferentiableAt ℝ f b) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) b = deriv f b := by
  exact hfb.derivWithin ((uniqueDiffOn_Icc h₁) _ ⟨h₁.le, le_rfl⟩)

/- Theorem 4.2.11 (Darboux): If `f : [a, b] → ℝ` is differentiable and `y`
lies strictly between `deriv f a` and `deriv f b`, then some `c ∈ (a, b)`
has `deriv f c = y`. -/
#check (darboux_deriv : ∀ {f : ℝ → ℝ} {a b y : ℝ} (_h₁ : a < b)
    (_hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (_ha : DifferentiableAt ℝ f a) (_hb : DifferentiableAt ℝ f b)
    (_hy : (deriv f a < y ∧ y < deriv f b) ∨ (deriv f a > y ∧ y > deriv f b)),
    ∃ c ∈ Set.Ioo a b, deriv f c = y)

/- Example 4.2.12: the function `x ↦ (x * sin (1/x))^2` is differentiable on `ℝ`,
has derivative `0` at the origin, but its derivative is not continuous there. -/
#check (Real.oscillatorySquared : ℝ → ℝ)

#check (Real.oscillatorySquared_abs_le_square : ∀ (x : ℝ),
    |Real.oscillatorySquared x| ≤ x ^ 2)

#check (Real.hasDerivAt_oscillatorySquared_zero : HasDerivAt Real.oscillatorySquared 0 0)

#check (Real.hasDerivAt_oscillatorySquared_of_ne_zero : ∀ {x : ℝ} (_hx : x ≠ 0),
    HasDerivAt Real.oscillatorySquared
      (2 * Real.sin x⁻¹ *
        (x * Real.sin x⁻¹ - Real.cos x⁻¹)) x)

#check (Real.differentiable_oscillatorySquared : Differentiable ℝ Real.oscillatorySquared)

#check (Real.deriv_oscillatorySquared_of_ne_zero : ∀ {x : ℝ} (_hx : x ≠ 0),
    deriv Real.oscillatorySquared x =
      2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹ - Real.cos x⁻¹))

#check (Real.deriv_oscillatorySquared_at_zero : deriv Real.oscillatorySquared 0 = 0)

#check (Real.oscillatorySquared_isGlobalMin : IsMinOn Real.oscillatorySquared Set.univ 0)

#check (Real.oscSeq₁ : ℕ → ℝ)

#check (Real.oscSeq₂ : ℕ → ℝ)

#check (Real.oscSeq₁_pos : ∀ (n : ℕ),
    0 < Real.oscSeq₁ n)

#check (Real.oscSeq₂_pos : ∀ (n : ℕ),
    0 < Real.oscSeq₂ n)

#check (Filter.tendsto_atTop_add_const_right : ∀ (l : Filter ℕ) {f : ℕ → ℝ} (C : ℝ) (_hf : Tendsto f l atTop),
    Tendsto (fun x => f x + C) l atTop)

example {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) * a + b) atTop atTop := by
  exact Filter.tendsto_atTop_add_const_right _ _
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const ha)

#check (Real.oscSeq₁_tendsto_zero : Tendsto Real.oscSeq₁ atTop (𝓝 (0 : ℝ)))

#check (Real.oscSeq₂_tendsto_zero : Tendsto Real.oscSeq₂ atTop (𝓝 (0 : ℝ)))

#check (Real.sin_inv_oscSeq₁ : ∀ (n : ℕ),
    Real.sin (Real.oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2)

#check (Real.cos_inv_oscSeq₁ : ∀ (n : ℕ),
    Real.cos (Real.oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2)

#check (Real.sin_inv_oscSeq₂ : ∀ (n : ℕ),
    Real.sin (Real.oscSeq₂ n)⁻¹ = Real.sqrt 2 / 2)

#check (Real.cos_inv_oscSeq₂ : ∀ (n : ℕ),
    Real.cos (Real.oscSeq₂ n)⁻¹ = -Real.sin (Real.oscSeq₂ n)⁻¹)

#check (Real.deriv_oscillatorySquared_oscSeq₁ : ∀ (n : ℕ),
    deriv Real.oscillatorySquared (Real.oscSeq₁ n) = Real.oscSeq₁ n - 1)

#check (Real.deriv_oscillatorySquared_oscSeq₂ : ∀ (n : ℕ),
    deriv Real.oscillatorySquared (Real.oscSeq₂ n) = Real.oscSeq₂ n + 1)

#check (Real.deriv_oscillatorySquared_not_continuous_at_zero : ¬ ContinuousAt (fun x => deriv Real.oscillatorySquared x) 0)

#check (Real.deriv_oscillatorySquared_sign_changes : ∀ ε > 0, ∃ x₁ x₂,
      x₁ ∈ Set.Ioo (-ε) ε ∧ x₂ ∈ Set.Ioo (-ε) ε ∧
      deriv Real.oscillatorySquared x₁ < 0 ∧ deriv Real.oscillatorySquared x₂ > 0)

end Section02
end Chap04

#check (ne_of_gt : ∀ {a b : ℝ}, b < a → a ≠ b)

example (n : ℕ) : Real.oscSeq₁ n ≠ 0 := ne_of_gt (Real.oscSeq₁_pos n)

#check (ne_of_gt : ∀ {a b : ℝ}, b < a → a ≠ b)

example (n : ℕ) : Real.oscSeq₂ n ≠ 0 := ne_of_gt (Real.oscSeq₂_pos n)

