module

public import ReasLib.Analysis.Calculus.Contraction

@[expose] public section

section Chap06
section Section06

/- Helper for Proposition 6.13(2): continuity of `derivWithin` and the pointwise bound
`|derivWithin| < 1` on `Icc a b` imply a uniform constant `c0 < 1` with
`‖derivWithin f (Icc a b) x‖ ≤ c0` on `Icc a b`.

Original statement:
lemma helperForProposition_6_13_2_uniformDerivWithinNormUpperBound
    {a b : ℝ} (f : ℝ → ℝ)
    (hcontDeriv : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b))
    (hderiv_lt_one : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| < (1 : ℝ)) :
    ∃ c0 : ℝ, c0 < 1 ∧
      ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c0

Specialize the canonical theorem below to s = Set.Icc a b,
g = fun x => ‖derivWithin f (Set.Icc a b) x‖, and r = 1.
Use isCompact_Icc, hcontDeriv.norm, and Real.norm_eq_abs to recover
the original pointwise hypothesis and uniform bound, including the empty interval. -/
#check (IsCompact.exists_forall_le' (α := OrderDual ℝ) :
  ∀ {g : ℝ → ℝ} {s : Set ℝ}, IsCompact s → ContinuousOn g s →
    ∀ {r : ℝ}, (∀ x ∈ s, g x < r) →
      ∃ c : ℝ, c < r ∧ ∀ x ∈ s, g x ≤ c)

/- Helper for Proposition 6.13(2): a uniform bound on `‖derivWithin f (Icc a b) x‖`
implies the Lipschitz estimate `|f x - f y| ≤ c * |x - y|` on `Icc a b`.

Original statement:
lemma helperForProposition_6_13_2_absDifferenceBoundFromDerivWithinBound
    {a b : ℝ} (f : ℝ → ℝ)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    {c : ℝ}
    (hderiv_le : ∀ z ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) z‖ ≤ c) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ c * |x - y|

Specialize the canonical theorem below to s = Set.Icc a b and C = c,
use convex_Icc a b, and interchange its x and y arguments.
Rewriting real norms with Real.norm_eq_abs gives the original estimate. -/
#check (Convex.norm_image_sub_le_of_norm_derivWithin_le (𝕜 := ℝ) (G := ℝ) :
  ∀ {f : ℝ → ℝ} {s : Set ℝ} {x y : ℝ} {C : ℝ},
    DifferentiableOn ℝ f s → (∀ z ∈ s, ‖derivWithin f s z‖ ≤ C) →
      Convex ℝ s → x ∈ s → y ∈ s → ‖f y - f x‖ ≤ C * ‖y - x‖)

/- Helper for Proposition 6.13(2): from a strict upper bound `c0 < 1` on
`‖derivWithin f (Icc a b) x‖`, build a positive contraction constant `c ∈ (0,1)`.

Original statement:
lemma helperForProposition_6_13_2_positiveContractionConstant
    {a b : ℝ} (f : ℝ → ℝ) {c0 : ℝ}
    (hc0_lt_one : c0 < 1)
    (hbound : ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c0) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c

The construction c = max c0 ((1 : ℝ) / 2) is absorbed into the proof
of the combined theorem: le_max_right gives positivity, max_lt gives
c < 1, and le_max_left preserves the derivative norm bound. -/

/- Proposition 6.13(2): if `f : [a,b] → [a,b]` is differentiable, `f'` is continuous on
`[a,b]`, and `|f'(x)| < 1` for all `x ∈ [a,b]`, then there exists `c ∈ (0,1)` such that
`|f(x) - f(y)| ≤ c * |x - y|` for all `x,y ∈ [a,b]`. In particular, the induced self-map
of `[a,b]` is a strict contraction for the metric `d(x,y) = |x - y|`. -/
#check (deriv_strict_bound_on_interval_implies_strict_contraction :
  ∀ {a b : ℝ} (f : ℝ → ℝ),
    Set.MapsTo f (Set.Icc a b) (Set.Icc a b) →
    DifferentiableOn ℝ f (Set.Icc a b) →
    ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| < (1 : ℝ)) →
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ c * |x - y|)

end Section06
end Chap06
