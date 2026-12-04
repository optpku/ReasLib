/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import ReasLib.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Analysis.Convex.SubdifferentialGradient
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Tactic.FunProp
public import ReasLib.Analysis.Convex.Subdifferential.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Gradient
public import ReasLib.MergeRecovery.PrivateAccess

/-!
# Stationary points of composite objectives

For an extended-real objective `f + g`, stationarity means that the negative
gradient functional of the differentiable term `f` belongs to the subdifferential
of `g`. For proper summands with convex `g`, local minimality implies stationarity
at a differentiability point in the effective domain of `g`, provided that domain
lies in the interior of the finite domain of `f`. If `f` is also convex,
stationarity characterizes global minimizers.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

universe u

open InnerProductSpace (toDual)
open Filter
open scoped Gradient Topology Pointwise

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point is stationary for a composite objective `f + g` when `f` is differentiable there
and the negative Riesz functional of its gradient belongs to the algebraic subdifferential of
`g` at that point. -/
def is_stationary_point (f g : E → EReal) (x : E) : Prop :=
  is_differentiable_at f x ∧
    (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E) ∈ subdifferential g x

/-- Composite stationarity is equivalent to differentiability of the smooth term and membership
of its negative gradient functional in the algebraic subdifferential of the other term. -/
@[simp] theorem is_stationary_point_iff {f g : E → EReal} {x : E} :
    is_stationary_point f g x ↔
      is_differentiable_at f x ∧
        (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E) ∈ subdifferential g x :=
  Iff.rfl

variable {f g : E → EReal} {xStar : E}

/-- Local minimality of a differentiable-plus-convex composite forces the gradient functional
to dominate the decrease of the convex summand toward any point in its effective domain. -/
lemma compositeDirectionalLowerBound_of_isLocalMin
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hlocal : IsLocalMin (fun x ↦ f x + g x) xStar)
    {y : E} (hy : y ∈ effective_domain g) :
    (g xStar).toReal - (g y).toReal ≤
      toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar) := by
  let line : ℝ → E := fun t ↦ (1 - t) • xStar + t • y
  have hxStar_finite : xStar ∈ finite_domain f := interior_subset (hdom hxStar)
  have hlineLocal : IsLocalMin (fun t : ℝ ↦ (fun x ↦ f x + g x) (line t)) 0 := by
    -- Compose the local minimum with the affine line segment through `xStar` and `y`.
    have hlocalAtLineZero : IsLocalMin (fun x ↦ f x + g x) (line 0) := by
      simpa [line] using hlocal
    exact hlocalAtLineZero.comp_continuous (by
      fun_prop)
  have hlineRight :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (fun x ↦ f x + g x) xStar ≤ (fun x ↦ f x + g x) (line t) := by
    -- Restrict the local comparison inequality to the right-hand neighborhood used by the
    -- directional derivative.
    simpa [IsMinFilter, line] using hlineLocal.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ))
  have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := by
    simpa [Set.mem_Iio] using!
      (show Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) from
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hquotTendsto :
      Tendsto (fun t : ℝ ↦ ((f (line t)).toReal - (f xStar).toReal) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar))) := by
    have hlineDeriv :
        HasLineDerivAt ℝ (fun z ↦ (f z).toReal)
          (toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar))
          xStar (y - xStar) := by
      simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
        hdiff.2.hasGradientAt.hasFDerivAt.hasLineDerivAt (y - xStar)
    -- Rewrite the line derivative through the segment parametrization.
    simpa [line, sub_eq_add_neg, add_smul, smul_sub, add_comm, add_left_comm, add_assoc,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hlineDeriv.tendsto_slope_zero_right
  have hlowerEventually :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (g xStar).toReal - (g y).toReal ≤
          ((f (line t)).toReal - (f xStar).toReal) / t := by
    filter_upwards [hlineRight, hpos, hlt1] with t hmin htpos ht1
    have hline_mem_g : line t ∈ effective_domain g := by
      -- Convexity keeps the segment between `xStar` and `y` inside `effective_domain g`.
      have hseg :
          t • y + (1 - t) • xStar ∈ effective_domain g :=
        combo_mem_effective_domain_of_is_convex_function hgconvex hy hxStar ⟨htpos.le, ht1.le⟩
      simpa [line, add_comm, add_left_comm, add_assoc] using hseg
    have hline_finite : line t ∈ finite_domain f := interior_subset (hdom hline_mem_g)
    have hFxStar :
        (fun x ↦ f x + g x) xStar = (((f xStar).toReal + (g xStar).toReal : ℝ) : EReal) := by
      -- At `xStar`, both terms are finite, so the composite objective is the corresponding
      -- real sum.
      have hFtop : (fun x ↦ f x + g x) xStar ≠ ⊤ := by
        change f xStar + g xStar ≠ ⊤
        exact (EReal.add_lt_top (mem_effective_domain.mp hxStar_finite.1).ne
          (mem_effective_domain.mp hxStar).ne).ne
      have hFbot : (fun x ↦ f x + g x) xStar ≠ ⊥ := by
        change f xStar + g xStar ≠ ⊥
        simpa using
          (EReal.add_ne_bot_iff : f xStar + g xStar ≠ ⊥ ↔ f xStar ≠ ⊥ ∧ g xStar ≠ ⊥).2
            ⟨hxStar_finite.2, hgproper.ne_bot xStar⟩
      calc
        (fun x ↦ f x + g x) xStar = ((((fun x ↦ f x + g x) xStar).toReal : ℝ) : EReal) := by
          symm
          exact EReal.coe_toReal hFtop hFbot
        _ = (((f xStar).toReal + (g xStar).toReal : ℝ) : EReal) := by
          congr 1
          change (f xStar + g xStar).toReal = _
          exact EReal.toReal_add (mem_effective_domain.mp hxStar_finite.1).ne hxStar_finite.2
            (mem_effective_domain.mp hxStar).ne (hgproper.ne_bot xStar)
    have hFline :
        (fun x ↦ f x + g x) (line t) = (((f (line t)).toReal + (g (line t)).toReal : ℝ) : EReal) := by
      -- The same finiteness rewrite holds at nearby feasible comparison points on the segment.
      have hFtop : (fun x ↦ f x + g x) (line t) ≠ ⊤ := by
        change f (line t) + g (line t) ≠ ⊤
        exact (EReal.add_lt_top (mem_effective_domain.mp hline_finite.1).ne
          (mem_effective_domain.mp hline_mem_g).ne).ne
      have hFbot : (fun x ↦ f x + g x) (line t) ≠ ⊥ := by
        change f (line t) + g (line t) ≠ ⊥
        simpa using
          (EReal.add_ne_bot_iff : f (line t) + g (line t) ≠ ⊥ ↔
              f (line t) ≠ ⊥ ∧ g (line t) ≠ ⊥).2
            ⟨hline_finite.2, hgproper.ne_bot (line t)⟩
      calc
        (fun x ↦ f x + g x) (line t) = ((((fun x ↦ f x + g x) (line t)).toReal : ℝ) : EReal) := by
          symm
          exact EReal.coe_toReal hFtop hFbot
        _ = (((f (line t)).toReal + (g (line t)).toReal : ℝ) : EReal) := by
          congr 1
          change (f (line t) + g (line t)).toReal = _
          exact EReal.toReal_add (mem_effective_domain.mp hline_finite.1).ne hline_finite.2
            (mem_effective_domain.mp hline_mem_g).ne (hgproper.ne_bot (line t))
    have hminReal :
        (f xStar).toReal + (g xStar).toReal ≤
          (f (line t)).toReal + (g (line t)).toReal := by
      have hminCoe :
          (((f xStar).toReal + (g xStar).toReal : ℝ) : EReal) ≤
            (((f (line t)).toReal + (g (line t)).toReal : ℝ) : EReal) := by
        simpa [hFxStar, hFline] using hmin
      exact EReal.coe_le_coe_iff.mp hminCoe
    have hglineLe :
        (g (line t)).toReal ≤
          (1 - t) * (g xStar).toReal + t * (g y).toReal := by
      have hsum : (1 - t) + t = 1 := by ring
      have hconvReal :
          ConvexOn ℝ (effective_domain g) (fun z ↦ (g z).toReal) :=
        convexOn_toReal_of_is_convex_function hgconvex (fun z _ ↦ hgproper.ne_bot z)
      -- Apply the real-valued convexity inequality for `g` on the segment.
      simpa [line, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using
        hconvReal.2 hxStar hy (sub_nonneg.mpr ht1.le) htpos.le hsum
    have hmul :
        t * ((g xStar).toReal - (g y).toReal) ≤
          (f (line t)).toReal - (f xStar).toReal := by
      -- Combine local minimality of `f + g` with convexity of `g` and rearrange.
      linarith
    have hmul' :
        ((g xStar).toReal - (g y).toReal) * t ≤
          (f (line t)).toReal - (f xStar).toReal := by
      simpa [mul_comm] using hmul
    exact (le_div_iff₀ htpos).2 hmul'
  -- Pass to the right-hand limit to recover the gradient bound.
  exact ge_of_tendsto hquotTendsto hlowerEventually

/-- Composite stationarity with a convex smooth summand gives a zero algebraic subgradient
of the sum. -/
lemma zero_mem_subdifferential_composite_of_isStationaryPoint
    (hfconvex : is_convex_function f)
    (hstat : is_stationary_point f g xStar) :
    (0 : Module.Dual ℝ E) ∈ subdifferential (fun x ↦ f x + g x) xStar := by
  rw [is_stationary_point_iff] at hstat
  have hsubf :
      (toDual ℝ E (∇ (fun y ↦ (f y).toReal) xStar) : Module.Dual ℝ E) ∈
        subdifferential f xStar :=
    toDualGradient_mem_subdifferential_of_convex_differentiableAt
      (f := f) (xStar := xStar) hfconvex hstat.1
  have hsubg :
      (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) xStar) : Module.Dual ℝ E) ∈
        subdifferential g xStar :=
    hstat.2
  have hsum :
      (0 : Module.Dual ℝ E) ∈ subdifferential f xStar + subdifferential g xStar := by
    -- The gradient subgradient for `f` and the stationary subgradient for `g` cancel exactly.
    rw [Set.mem_add]
    refine ⟨(toDual ℝ E (∇ (fun y ↦ (f y).toReal) xStar) : Module.Dual ℝ E), hsubf,
      (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) xStar) : Module.Dual ℝ E), hsubg, ?_⟩
    simp
  change (0 : Module.Dual ℝ E) ∈ subdifferential (fun x ↦ f x + g x) xStar
  exact sum_subdifferential_subset_subdifferential_add f g xStar hsum

/-- A feasible local minimizer of a proper smooth-plus-convex composite is stationary
when the effective domain of the convex summand lies in the interior finite domain of the smooth term. -/
theorem is_stationary_point_of_isLocalMin
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hlocal : IsLocalMin (fun x ↦ f x + g x) xStar) :
    is_stationary_point f g xStar := by
  rw [is_stationary_point_iff]
  refine ⟨hdiff, ?_⟩
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hxStar, ?_⟩
  intro y hy
  have hgrad :
      (g xStar).toReal - (g y).toReal ≤
        toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar) :=
    compositeDirectionalLowerBound_of_isLocalMin
      (f := f) (g := g) (xStar := xStar)
      hgproper hgconvex hdom hxStar hdiff hlocal hy
  have hgx :
      g xStar = (((g xStar).toReal : ℝ) : EReal) := by
    symm
    exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxStar)) (hgproper.ne_bot xStar)
  have hgy :
      g y = (((g y).toReal : ℝ) : EReal) := by
    symm
    exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hy)) (hgproper.ne_bot y)
  have hreal' :
      (g xStar).toReal -
          toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar) ≤
        (g y).toReal := by
    linarith
  have hreal :
      (g xStar).toReal +
          ((-toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) : Module.Dual ℝ E) (y - xStar)) ≤
        (g y).toReal := by
    -- Rewrite the negative functional evaluation into subtraction once, then reuse the real bound.
    simpa [LinearMap.neg_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hreal'
  have hEReal :
      (((g xStar).toReal +
          ((-toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) : Module.Dual ℝ E) (y - xStar)) : ℝ) :
          EReal) ≤ (((g y).toReal : ℝ) : EReal) :=
    EReal.coe_le_coe hreal
  have htarget :
      g xStar +
          (((-toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) : Module.Dual ℝ E) (y - xStar) : ℝ) :
            EReal) ≤
        g y := by
    rw [hgx, hgy]
    simpa [EReal.coe_add] using hEReal
  simpa [ge_iff_le] using htarget

/-- For a proper convex composite satisfying the interior-domain qualification, a feasible
differentiability point is a global minimizer on the whole space exactly when it is stationary. -/
theorem isMinOn_univ_iff_is_stationary_point
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hfconvex : is_convex_function f) :
    IsMinOn (fun x ↦ f x + g x) Set.univ xStar ↔
      is_stationary_point f g xStar := by
  constructor
  · intro hmin
    have hlocal : IsLocalMin (fun x ↦ f x + g x) xStar := hmin.isLocalMin (by simp)
    -- A global minimizer is in particular a local minimizer, so part (1) applies directly.
    exact is_stationary_point_of_isLocalMin
      hfproper hgproper hgconvex hdom hxStar hdiff hlocal
  · intro hstat
    have hzero := zero_mem_subdifferential_composite_of_isStationaryPoint
      (f := f) (g := g) (xStar := xStar) hfconvex hstat
    rw [mem_subdifferential] at hzero
    rw [isMinOn_univ_iff]
    intro y
    simpa [is_subgradient_at] using hzero.2 y

/-- For a proper convex composite satisfying the interior-domain qualification, a feasible
differentiability point minimizes over the effective domain of the second summand exactly when
it is stationary. -/
theorem isMinOn_iff_is_stationary_point
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hfconvex : is_convex_function f) :
    IsMinOn (fun x ↦ f x + g x) (effective_domain g) xStar ↔
      is_stationary_point f g xStar := by
  constructor
  · intro hmin
    have huniv : IsMinOn (fun x ↦ f x + g x) Set.univ xStar := by
      rw [isMinOn_univ_iff]
      intro y
      by_cases hy : y ∈ effective_domain g
      · exact (isMinOn_iff.mp hmin) y hy
      · calc
          (fun x ↦ f x + g x) xStar ≤ ⊤ := le_top
          _ = (fun x ↦ f x + g x) y := by
            symm
            exact compositeObjective_eq_top_of_not_memEffectiveDomain
              (f := f) (g := g) hfproper hy
    exact
      (isMinOn_univ_iff_is_stationary_point
        hfproper hgproper hgconvex hdom hxStar hdiff hfconvex).1 huniv
  · intro hstat
    have huniv :=
      (isMinOn_univ_iff_is_stationary_point
        hfproper hgproper hgconvex hdom hxStar hdiff hfconvex).2 hstat
    rw [isMinOn_iff] at huniv ⊢
    -- Restrict the global minimality inequality to the feasible set `effective_domain g`.
    intro y hy
    exact huniv y (by simp)

end
