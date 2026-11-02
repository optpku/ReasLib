import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_5
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_22
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Theorem_3_13
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReasLib.MergeRecovery.PrivateAccess

open scoped Interval
open scoped Gradient

section

/- Lemma 5.22 is `source-facing`: it asks for a scalar-valued selection of one-dimensional
subgradients along an interval. The owner abstractions already exist upstream as Chapter 2's
`is_convex_function` and Chapter 3's `subdifferential`; on `ℝ`, the canonical reusable public
surface is the vector-side bridge `innerProductSubdifferential`, so the slope `g : ℝ` should appear
directly as a point of that set rather than through a parallel strong-dual wrapper. -/

/- A real slope `g` belongs to the one-dimensional Euclidean subdifferential of `f` at `t`
exactly when the supporting-line inequality with slope `g` holds at every point. -/
theorem source0_real_slope_mem_euclideanSubdifferential_iff
    {f : ℝ → EReal} {t g : ℝ} :
    g ∈ innerProductSubdifferential f t ↔
      t ∈ effective_domain f ∧ ∀ y : ℝ, f y ≥ f t + ((g * (y - t) : ℝ) : EReal) := by
  -- Rewrite Euclidean subgradient membership into the owner affine-support inequality.
  rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential]
  have happly : ∀ y : ℝ, (InnerProductSpace.toDualMap ℝ ℝ g : Module.Dual ℝ ℝ) (y - t) = g * (y - t) := by
    intro y
    simpa [InnerProductSpace.toDualMap_apply_apply] using (RCLike.inner_apply' g (y - t))
  simp [is_subgradient_at, ge_iff_le, happly]

/- A real-valued function `h` is a subgradient selection on `[a, b]` when it is interval
integrable on `[a, b]` and every interior value `h t` belongs to the one-dimensional Euclidean
subdifferential of `f` at `t`. -/
def source0_IsSubgradientSelectionOnInterval (f : ℝ → EReal) (a b : ℝ) (h : ℝ → ℝ) : Prop :=
  IntervalIntegrable h MeasureTheory.volume a b ∧
    ∀ t ∈ Set.Ioo a b, h t ∈ innerProductSubdifferential f t

namespace source0_IsSubgradientSelectionOnInterval

/- A subgradient selection on `[a, b]` is interval integrable on that interval. -/
theorem intervalIntegrable
    {f : ℝ → EReal} {a b : ℝ} {h : ℝ → ℝ}
    (hh : source0_IsSubgradientSelectionOnInterval f a b h) :
    IntervalIntegrable h MeasureTheory.volume a b :=
  hh.1

/- A subgradient selection on `[a, b]` takes values in the one-dimensional Euclidean
subdifferential at every interior point. -/
theorem mem_euclideanSubdifferential
    {f : ℝ → EReal} {a b : ℝ} {h : ℝ → ℝ}
    (hh : source0_IsSubgradientSelectionOnInterval f a b h) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    h t ∈ innerProductSubdifferential f t :=
  hh.2 t ht

end source0_IsSubgradientSelectionOnInterval

/- Helper for Lemma 5.22: an interior point of `[a, b]` belongs to the interior of
`effective_domain f` as soon as `Set.Icc a b ⊆ effective_domain f`. -/
lemma source0_euclideanSubdifferential_nonempty_of_mem_Ioo
    (f : ℝ → EReal) (h_convex : is_convex_function f) {a b t : ℝ}
    (hdom : Set.Icc a b ⊆ effective_domain f) (ht : t ∈ Set.Ioo a b) :
    Set.Nonempty (innerProductSubdifferential f t) := by
  have ht_int : t ∈ interior (effective_domain f) :=
    mem_interior_effectiveDomain_of_mem_Ioo hdom ht
  rcases strongDualSubdifferential_nonempty_at_interior_point (f := f) h_convex ht_int with
    ⟨φ, hφ⟩
  rcases (InnerProductSpace.toDual ℝ ℝ).surjective φ with ⟨z, rfl⟩
  refine ⟨z, ?_⟩
  -- Convert the strong-dual witness back through the Riesz map.
  rw [mem_innerProductSubdifferential_iff]
  simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hφ

/- Helper for Lemma 5.22: if `g x = (f x).toReal` is absolutely continuous on `[a, b]`, then
the derivative-based selection together with arbitrary interior fallback subgradients gives the
required interval-integrable subgradient field and endpoint integral identity. -/
theorem source0_exists_subgradient_selection_of_absolutelyContinuousToReal
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_convex : is_convex_function f)
    {a b : ℝ} (hab : a < b) (hdom : Set.Icc a b ⊆ effective_domain f)
    (hac : AbsolutelyContinuousOnInterval (fun x ↦ (f x).toReal) a b) :
    ∃ h : ℝ → ℝ,
      source0_IsSubgradientSelectionOnInterval f a b h ∧
        (f b).toReal - (f a).toReal = ∫ t in a..b, h t := by
  classical
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  let h : ℝ → ℝ := fun t ↦
    if htdiff : DifferentiableAt ℝ g t then
      deriv g t
    else if ht : t ∈ Set.Ioo a b then
      Classical.choose (source0_euclideanSubdifferential_nonempty_of_mem_Ioo f h_convex hdom ht)
    else
      0
  have hh_subgrad : ∀ t ∈ Set.Ioo a b, h t ∈ innerProductSubdifferential f t := by
    intro t ht
    by_cases htdiff : DifferentiableAt ℝ g t
    · -- At differentiability points, the convex extended-real function has the gradient singleton
      -- as its strong-dual subdifferential, hence the Euclidean representative is a subgradient.
      have ht_finite : t ∈ interior (finite_domain f) := by
        have ht_int : t ∈ interior (effective_domain f) :=
          mem_interior_effectiveDomain_of_mem_Ioo hdom ht
        simpa [finite_domain_eq_effective_domain hne_bot] using ht_int
      have hdiff_ext : is_differentiable_at f t := ⟨ht_finite, htdiff⟩
      have hsingle :
          strongDualSubdifferential f t = {InnerProductSpace.toDual ℝ ℝ (∇ g t)} := by
        simpa [g] using
          subdifferential_eq_singleton_gradient_of_differentiableAt f t h_convex hdiff_ext
      have hmem :
          deriv g t ∈ innerProductSubdifferential f t := by
        have hstrong : InnerProductSpace.toDual ℝ ℝ (∇ g t) ∈ strongDualSubdifferential f t := by
          simp [hsingle]
        rw [mem_innerProductSubdifferential_iff]
        simpa [g, gradient_eq_deriv', InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hstrong
      simpa only [h, htdiff] using! hmem
    · -- At the exceptional interior points, use the arbitrary Euclidean subgradient witness.
      simpa only [h, htdiff, ht] using!
        Classical.choose_spec (source0_euclideanSubdifferential_nonempty_of_mem_Ioo f h_convex hdom ht)
  have hh_eq_deriv :
      h =ᵐ[MeasureTheory.volume.restrict (Ι a b)] deriv g := by
    exact (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 <| by
      filter_upwards [hac.ae_differentiableAt] with t htdiff ht
      have ht_ioc : t ∈ Set.Ioc a b := by
        simpa [Set.uIoc_of_le hab.le] using ht
      have hdiff : DifferentiableAt ℝ g t := by
        apply htdiff
        simpa [Set.uIcc_of_le hab.le] using (show t ∈ Set.Icc a b from ⟨ht_ioc.1.le, ht_ioc.2⟩)
      simp [h, g, hdiff]
  have hh_int : IntervalIntegrable h MeasureTheory.volume a b :=
    hac.intervalIntegrable_deriv.congr_ae hh_eq_deriv.symm
  refine ⟨h, ⟨hh_int, hh_subgrad⟩, ?_⟩
  -- Replace `h` by `deriv g` almost everywhere and finish with the absolute-continuity FTC.
  calc
    (f b).toReal - (f a).toReal = g b - g a := rfl
    _ = ∫ t in a..b, deriv g t := by
      symm
      simpa [g] using hac.integral_deriv_eq_sub
    _ = ∫ t in a..b, h t := by
      symm
      exact intervalIntegral.integral_congr_ae_restrict hh_eq_deriv

/- Helper for Lemma 5.22: the right derivative of `x ↦ (f x).toReal` at an interior point of
`[a, b]` is a Euclidean subgradient of `f` at that point. -/
lemma source0_rightDeriv_mem_euclideanSubdifferentialOnIoo
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_convex : is_convex_function f)
    {a b t : ℝ} (hdom : Set.Icc a b ⊆ effective_domain f) (ht : t ∈ Set.Ioo a b) :
    derivWithin (fun x ↦ (f x).toReal) (Set.Ioi t) t ∈ innerProductSubdifferential f t := by
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hconv : ConvexOn ℝ (effective_domain f) g :=
    convexOn_toReal_of_is_convex_function h_convex (fun x _ ↦ hne_bot x)
  have ht_int : t ∈ interior (effective_domain f) :=
    mem_interior_effectiveDomain_of_mem_Ioo hdom ht
  have ht_dom : t ∈ effective_domain f := interior_subset ht_int
  rw [source0_real_slope_mem_euclideanSubdifferential_iff]
  constructor
  · exact ht_dom
  · intro y
    by_cases hy_dom : y ∈ effective_domain f
    · rcases lt_trichotomy y t with hyt | rfl | hty
      · -- For points to the left of `t`, compare the secant slope with the left and right
        -- derivatives of the convex real restriction.
        have hslope :
            slope g y t ≤ derivWithin g (Set.Iio t) t :=
          hconv.slope_le_leftDeriv_of_mem_interior hy_dom ht_int hyt
        have hleft_right :
            derivWithin g (Set.Iio t) t ≤ derivWithin g (Set.Ioi t) t :=
          hconv.leftDeriv_le_rightDeriv_of_mem_interior ht_int
        have hreal :
            g y ≥ g t + derivWithin g (Set.Ioi t) t * (y - t) := by
          have hle :
              slope g y t ≤ derivWithin g (Set.Ioi t) t :=
            hslope.trans hleft_right
          have hslope_eq : g y - g t = slope g y t * (y - t) := by
            have hs :
                (t - y) * slope g y t = g t - g y := by
              simpa [smul_eq_mul] using (sub_smul_slope g y t)
            calc
              g y - g t = -(g t - g y) := by ring
              _ = -((t - y) * slope g y t) := by rw [hs]
              _ = slope g y t * (y - t) := by ring
          have hyt_sign : y - t < 0 := sub_neg.mpr hyt
          nlinarith [hle, hslope_eq]
        have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal (mem_effective_domain.mp hy_dom).ne (hne_bot y)).symm
        have ht_val : f t = (((f t).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal (mem_effective_domain.mp ht_dom).ne (hne_bot t)).symm
        rw [hy_val, ht_val, ← EReal.coe_add]
        exact_mod_cast hreal
      · -- At the basepoint, the supporting-line inequality is an equality.
        have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal (mem_effective_domain.mp hy_dom).ne (hne_bot y)).symm
        rw [hy_val, show y - y = 0 by ring, mul_zero, EReal.coe_zero, add_zero]
      · -- For points to the right of `t`, bound the secant slope below by the right derivative.
        have hslope :
            derivWithin g (Set.Ioi t) t ≤ slope g t y :=
          hconv.rightDeriv_le_slope_of_mem_interior ht_int hy_dom hty
        have hreal :
            g y ≥ g t + derivWithin g (Set.Ioi t) t * (y - t) := by
          have hslope_eq : g y - g t = slope g t y * (y - t) := by
            have hs :
                (y - t) * slope g t y = g y - g t := by
              simpa [smul_eq_mul] using (sub_smul_slope g t y)
            calc
              g y - g t = (y - t) * slope g t y := hs.symm
              _ = slope g t y * (y - t) := by ring
          have hty_sign : 0 < y - t := sub_pos.mpr hty
          nlinarith [hslope, hslope_eq]
        have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal (mem_effective_domain.mp hy_dom).ne (hne_bot y)).symm
        have ht_val : f t = (((f t).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal (mem_effective_domain.mp ht_dom).ne (hne_bot t)).symm
        rw [hy_val, ht_val, ← EReal.coe_add]
        exact_mod_cast hreal
    · -- Outside the effective domain, `f y = ⊤`, so the support inequality is trivial.
      have hytop : f y = ⊤ := by
        by_contra hnot_top
        apply hy_dom
        exact mem_effective_domain.mpr (lt_of_le_of_ne le_top hnot_top)
      simp [hytop]

/- Helper for Lemma 5.22: once the right derivative of `x ↦ (f x).toReal` is interval integrable
on `[a, b]`, the direct one-sided FTC route produces the required subgradient selection and
endpoint integral identity. -/
theorem source0_exists_subgradient_selection_of_rightDerivIntervalIntegrable
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) {a b : ℝ} (hab : a < b)
    (hdom : Set.Icc a b ⊆ effective_domain f)
    (hint :
      IntervalIntegrable (fun x ↦ derivWithin (fun y ↦ (f y).toReal) (Set.Ioi x) x)
        MeasureTheory.volume a b) :
    ∃ h : ℝ → ℝ,
      source0_IsSubgradientSelectionOnInterval f a b h ∧
        (f b).toReal - (f a).toReal = ∫ t in a..b, h t := by
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hcont : ContinuousOn g (Set.Icc a b) := by
    -- The Chapter 2 bridge supplies continuity of the finite-valued restriction on the effective
    -- domain, and the interval hypothesis restricts that continuity to `[a, b]`.
    exact
      (continuousOn_toReal_effective_domain
        h_closed h_convex (fun x _ ↦ hne_bot x)).mono hdom
  have hderiv :
      ∀ x ∈ Set.Ioo a b, HasDerivWithinAt g (derivWithin g (Set.Ioi x) x) (Set.Ioi x) x := by
    intro x hx
    -- Convexity gives the right derivative as the derivative within `Set.Ioi x` at every
    -- interior point of the effective domain.
    have hx_int : x ∈ interior (effective_domain f) :=
      mem_interior_effectiveDomain_of_mem_Ioo hdom hx
    have hconv : ConvexOn ℝ (effective_domain f) g :=
      convexOn_toReal_of_is_convex_function h_convex (fun z _ ↦ hne_bot z)
    exact hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hx_int
  refine ⟨fun x ↦ derivWithin g (Set.Ioi x) x, ⟨hint, ?_⟩, ?_⟩
  · -- The right derivative is a Euclidean subgradient at each interior point.
    intro t ht
    simpa [g] using
      source0_rightDeriv_mem_euclideanSubdifferentialOnIoo f hne_bot h_convex hdom ht
  · -- Apply the one-sided FTC to the interval-integrable right derivative.
    calc
      (f b).toReal - (f a).toReal = g b - g a := rfl
      _ = ∫ t in a..b, derivWithin g (Set.Ioi t) t := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab.le hcont hderiv hint

/- Helper for Lemma 5.22: the right derivative of `x ↦ (f x).toReal` is interval integrable on
the left half `[a, (a + b) / 2]` of the interval. -/
theorem source0_exists_subgradient_selection_eq_intervalIntegral
    (f : ℝ → EReal) (hne_bot : ∀ x, f x ≠ ⊥) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) {a b : ℝ} (hab : a < b)
    (hdom : Set.Icc a b ⊆ effective_domain f) :
    ∃ h : ℝ → ℝ,
      source0_IsSubgradientSelectionOnInterval f a b h ∧
        (f b).toReal - (f a).toReal = ∫ t in a..b, h t := by
  -- Route correction: replace the unavailable absolute-continuity bridge by the direct
  -- right-derivative FTC route. The only remaining analytic blocker is interval integrability of
  -- the right derivative on `[a, b]`.
  have hint :
      IntervalIntegrable (fun x ↦ derivWithin (fun y ↦ (f y).toReal) (Set.Ioi x) x)
        MeasureTheory.volume a b := by
    -- Split at the midpoint and use the shifted-function integrability bridge on each half.
    exact
      rightDeriv_intervalIntegrableOnIccOfLowerSemicontinuousConvex
        f hne_bot h_closed h_convex hab hdom
  exact
    source0_exists_subgradient_selection_of_rightDerivIntervalIntegrable
      f hne_bot h_closed h_convex hab hdom hint

end
