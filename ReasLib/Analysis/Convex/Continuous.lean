module

public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.Set
public import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

open scoped Topology WithTopConvexAnalysis

/-- A real-valued function convex on `D` in a finite-dimensional real normed space
is continuous on every open convex subset `S` of `D`. -/
theorem ConvexOn.continuousOn_of_open_convex_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D S : Set E} {f : E → ℝ} (hSD : S ⊆ D) (hS_open : IsOpen S)
    (hS_convex : Convex ℝ S) (hf : ConvexOn ℝ D f) : ContinuousOn f S :=
  ConvexOn.continuousOn hS_open (ConvexOn.subset hf hSD hS_convex)

private theorem convexOn_right_secant_bound
    {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {x z t : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxt : x ≤ t) (htz : t < z) :
    g t ≤ g x + ((t - x) / (z - x)) * (g z - g x) := by
  rcases eq_or_lt_of_le hxt with rfl | hxt
  · simp
  have hxz : x < z := lt_trans hxt htz
  have hzx0 : 0 < z - x := sub_pos.mpr hxz
  have hsec :
      (z - x) * g t ≤ (z - t) * g x + (t - x) * g z :=
    hg.secant_mono_aux1 hx hz hxt htz
  refine le_of_mul_le_mul_left ?_ hzx0
  calc
    (z - x) * g t ≤ (z - t) * g x + (t - x) * g z := hsec
    _ = (z - x) * (g x + ((t - x) / (z - x)) * (g z - g x)) := by
      field_simp [hzx0.ne']
      ring

private theorem convexOn_left_secant_bound
    {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {z x t : ℝ} (hz : z ∈ s) (hx : x ∈ s) (hzt : z < t) (htx : t ≤ x) :
    g t ≤ g x + ((x - t) / (x - z)) * (g z - g x) := by
  rcases eq_or_lt_of_le htx with rfl | htx
  · simp
  have hzx : z < x := lt_trans hzt htx
  have hxz0 : 0 < x - z := sub_pos.mpr hzx
  have hsec :
      (x - z) * g t ≤ (x - t) * g z + (t - z) * g x :=
    hg.secant_mono_aux1 hz hx hzt htx
  refine le_of_mul_le_mul_left ?_ hxz0
  calc
    (x - z) * g t ≤ (x - t) * g z + (t - z) * g x := hsec
    _ = (x - z) * (g x + ((x - t) / (x - z)) * (g z - g x)) := by
      field_simp [hxz0.ne']
      ring

private theorem coeff_mul_abs_lt_half
    {num den diff ε : ℝ}
    (hnum_nonneg : 0 ≤ num) (hden_pos : 0 < den)
    (hnum_lt : num < den * ε / (2 * (|diff| + 1))) (hε : 0 < ε) :
    (num / den) * |diff| < ε / 2 := by
  let A : ℝ := |diff| + 1
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hcoeff_nonneg : 0 ≤ num / den := div_nonneg hnum_nonneg hden_pos.le
  have hcoeff_lt : num / den < ε / (2 * A) := by
    have h' : num < (ε / (2 * A)) * den := by
      simpa [A, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hnum_lt
    exact (div_lt_iff₀ hden_pos).2 h'
  have hle : (num / den) * |diff| ≤ (num / den) * A := by
    have habs_le : |diff| ≤ A := by
      dsimp [A]
      nlinarith
    exact mul_le_mul_of_nonneg_left habs_le hcoeff_nonneg
  have hlt : (num / den) * A < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_right hcoeff_lt hApos
    have hEq : (ε / (2 * A)) * A = ε / 2 := by
      field_simp [A, hApos.ne']
    simpa [hEq] using hmul
  exact lt_of_le_of_lt hle hlt

/-- At a left endpoint of its effective domain, a lower semicontinuous convex
extended-real-valued function avoiding bottom on that domain has a continuous real-valued
restriction. -/
private lemma continuousWithinAt_toReal_of_leftEndpoint
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hleft : ∀ y ∈ effective_domain f, a ≤ y) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  let s : Set ℝ := effective_domain f
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hg_lsc : LowerSemicontinuousWithinAt g s a :=
    lowerSemicontinuousWithinAt_toReal_effectiveDomain h_closed h_ne_bot ha
  refine (continuousWithinAt_iff_lower_upperSemicontinuousWithinAt).2 ⟨hg_lsc, ?_⟩
  by_cases hsingle : ∀ y ∈ s, y = a
  · have hs_eq : s = ({a} : Set ℝ) := by
      ext y
      constructor
      · intro hy
        exact Set.mem_singleton_iff.mpr (hsingle y hy)
      · intro hy
        simpa [Set.mem_singleton_iff.mp hy] using! ha
    -- On a singleton effective domain, continuity is immediate.
    simpa [s, g, hs_eq] using
      (continuousWithinAt_singleton :
        ContinuousWithinAt g ({a} : Set ℝ) a).upperSemicontinuousWithinAt
  · have hnontrivial : ∃ c ∈ s, c ≠ a := by
      by_contra hnontrivial
      apply hsingle
      intro y hy
      by_contra hya
      exact hnontrivial ⟨y, hy, hya⟩
    rcases hnontrivial with ⟨c, hc, hca⟩
    have hac : a < c := lt_of_le_of_ne (hleft c hc) (Ne.symm hca)
    have hca_pos : 0 < c - a := sub_pos.mpr hac
    have hconv : ConvexOn ℝ s g := convexOn_toReal_of_is_convex_function h_convex h_ne_bot
    rw [upperSemicontinuousWithinAt_iff]
    intro y hy
    let ε : ℝ := y - g a
    have hε : 0 < ε := sub_pos.mpr hy
    let δ : ℝ := min ((c - a) / 2) ((c - a) * ε / (2 * (|g c - g a| + 1)))
    have hδ : 0 < δ := by
      dsimp [δ]
      exact lt_min (half_pos hca_pos) (by positivity)
    have hnear : ∀ᶠ x in 𝓝[s] a, x ∈ s ∧ x < a + δ := by
      simpa using! (inter_mem_nhdsWithin s (Iio_mem_nhds (lt_add_of_pos_right a hδ)))
    filter_upwards [hnear] with x hx
    have hax : a ≤ x := hleft x hx.1
    have hdist : x - a < δ := sub_lt_iff_lt_add'.2 hx.2
    have hδhalf : δ ≤ (c - a) / 2 := min_le_left _ _
    have hxc : x < c := by linarith
    have hδcoeff : δ ≤ (c - a) * ε / (2 * (|g c - g a| + 1)) := min_le_right _ _
    have hsmall := coeff_mul_abs_lt_half (sub_nonneg.mpr hax) hca_pos
      (hdist.trans_le hδcoeff) hε
    have hsec := convexOn_right_secant_bound hconv ha hc hax hxc
    have habs := mul_le_mul_of_nonneg_left (le_abs_self (g c - g a))
      (div_nonneg (sub_nonneg.mpr hax) hca_pos.le)
    have hbound : g x < g a + ε / 2 := by linarith only [hsec, habs, hsmall]
    dsimp [ε] at hbound
    linarith only [hbound, hy]

/-- At a right endpoint of its effective domain, a lower semicontinuous convex
extended-real-valued function avoiding bottom on that domain has a continuous real-valued
restriction. -/
private lemma continuousWithinAt_toReal_of_rightEndpoint
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hright : ∀ y ∈ effective_domain f, y ≤ a) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  let s : Set ℝ := effective_domain f
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hg_lsc : LowerSemicontinuousWithinAt g s a :=
    lowerSemicontinuousWithinAt_toReal_effectiveDomain h_closed h_ne_bot ha
  refine (continuousWithinAt_iff_lower_upperSemicontinuousWithinAt).2 ⟨hg_lsc, ?_⟩
  by_cases hsingle : ∀ y ∈ s, y = a
  · have hs_eq : s = ({a} : Set ℝ) := by
      ext y
      constructor
      · intro hy
        exact Set.mem_singleton_iff.mpr (hsingle y hy)
      · intro hy
        simpa [Set.mem_singleton_iff.mp hy] using! ha
    -- On a singleton effective domain, continuity is immediate.
    simpa [s, g, hs_eq] using
      (continuousWithinAt_singleton :
        ContinuousWithinAt g ({a} : Set ℝ) a).upperSemicontinuousWithinAt
  · have hnontrivial : ∃ c ∈ s, c ≠ a := by
      by_contra hnontrivial
      apply hsingle
      intro y hy
      by_contra hya
      exact hnontrivial ⟨y, hy, hya⟩
    rcases hnontrivial with ⟨c, hc, hca⟩
    have hca : c < a := lt_of_le_of_ne (hright c hc) hca
    have hac_pos : 0 < a - c := sub_pos.mpr hca
    have hconv : ConvexOn ℝ s g := convexOn_toReal_of_is_convex_function h_convex h_ne_bot
    let φ : ℝ → ℝ := fun x ↦
      (1 - (a - x) / (a - c)) * g a + ((a - x) / (a - c)) * g c
    have hφ_cont : ContinuousWithinAt φ s a := by
      -- The affine comparison function is continuous everywhere.
      exact (by fun_prop : ContinuousAt φ a).continuousWithinAt
    have hφ_upper : UpperSemicontinuousWithinAt φ s a :=
      hφ_cont.upperSemicontinuousWithinAt
    rw [upperSemicontinuousWithinAt_iff]
    intro y hy
    have hφa : φ a < y := by
      simpa [φ, g, hac_pos.ne'] using hy
    have hφ_event :
        ∀ᶠ x in 𝓝[s] a, φ x < y :=
      (upperSemicontinuousWithinAt_iff.mp hφ_upper) y hφa
    have hgtc : ∀ᶠ x in 𝓝[s] a, x ∈ s ∧ c < x := by
      simpa [s] using! (inter_mem_nhdsWithin s (Ioi_mem_nhds hca))
    filter_upwards [hgtc, hφ_event] with x hx hφx
    have hx_right : x ≤ a := hright x hx.1
    have hconv_bound : g x ≤ φ x := by
      dsimp [φ]
      calc
        g x ≤ g a + ((a - x) / (a - c)) * (g c - g a) :=
          convexOn_left_secant_bound hconv hc ha hx.2 hx_right
        _ = _ := by ring
    exact hconv_bound.trans_lt hφx

/-- The real-valued restriction of a lower semicontinuous convex extended-real-valued
function on `ℝ` is continuous on its effective domain if the function avoids bottom there. -/
theorem continuousOn_toReal_effective_domain
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  let s : Set ℝ := effective_domain f
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hs_convex : Convex ℝ s := effective_domain_convex_of_is_convex_function h_convex
  have hg_convex : ConvexOn ℝ s g := convexOn_toReal_of_is_convex_function h_convex h_ne_bot
  intro x hx
  by_cases hx_int : x ∈ interior s
  · -- Interior points are handled by mathlib's continuity theorem for real-valued convex functions.
    have hcont_int : ContinuousWithinAt g (interior s) x := hg_convex.continuousOn_interior x hx_int
    have hcont_at : ContinuousAt g x :=
      (continuousWithinAt_iff_continuousAt (isOpen_interior.mem_nhds hx_int)).1 hcont_int
    exact hcont_at.continuousWithinAt
  · -- A non-interior point of a convex subset of `ℝ` is a left or right endpoint.
    rcases endpointOrder_of_mem_convex_not_mem_interior hs_convex hx hx_int with hleft | hright
    · exact continuousWithinAt_toReal_of_leftEndpoint h_closed h_convex h_ne_bot hx hleft
    · exact continuousWithinAt_toReal_of_rightEndpoint h_closed h_convex h_ne_bot hx hright

/-- A proper lower semicontinuous convex extended-real-valued function on `ℝ` is
continuous on its effective domain. -/
theorem continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate
    {f : ℝ → EReal} (hproper : IsProperExtendedRealFunction f) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn f (effective_domain f) := by
  have hcore : ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) :=
    continuousOn_toReal_effective_domain h_closed h_convex (fun x _ ↦ hproper.ne_bot x)
  intro x hx
  have hcoe :
      ContinuousWithinAt (fun z ↦ (((f z).toReal : ℝ) : EReal)) (effective_domain f) x :=
    continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt (hcore x hx)
  -- On the effective domain, `f` agrees with its finite-valued coercion back to `EReal`.
  refine hcoe.congr ?_ ?_
  · intro z hz
    exact (EReal.coe_toReal (mem_effective_domain.mp hz).ne (hproper.ne_bot z)).symm
  · exact (EReal.coe_toReal (mem_effective_domain.mp hx).ne (hproper.ne_bot x)).symm

/-- The real-valued restriction of a proper lower semicontinuous convex
extended-real-valued function on `ℝ` is continuous on its effective domain. -/
theorem continuousOn_toReal_effective_domain_of_proper
    {f : ℝ → EReal} [IsProperExtendedRealFunction f] (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  -- Properness globally rules out `⊥`, so the generic `toReal` bridge applies directly.
  exact continuousOn_toReal_effective_domain
    h_closed h_convex (fun x _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) x)

/-- The real-valued restriction of a lower semicontinuous convex function on `ℝ`
avoiding bottom on its effective domain is continuous on that domain. -/
@[deprecated continuousOn_toReal_effective_domain (since := "2026-10-17")]
alias continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate :=
  continuousOn_toReal_effective_domain

/-- The real-valued restriction of a proper lower semicontinuous convex function on `ℝ`
is continuous on its effective domain. -/
@[deprecated continuousOn_toReal_effective_domain_of_proper (since := "2026-10-17")]
alias continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper :=
  continuousOn_toReal_effective_domain_of_proper

/-- The finite real part of a closed convex `WithTop ℝ`-valued function on `ℝ` is continuous
relative to its entire effective domain, including endpoints that belong to the domain. -/
theorem ClosedConvexFunction.continuousOn_withTopRealPart
    {f : ℝ → WithTop ℝ} (hf : ClosedConvexFunction f) :
    ContinuousOn (withTopRealPart f) (dom f) := by
  let F : ℝ → EReal := withTopToEReal ∘ f
  have hepi : realEpigraph F = constrainedEpigraph (dom f) f := by
    ext p
    change ((f p.1 : WithBot (WithTop ℝ)) ≤ ((p.2 : WithTop ℝ) : WithBot (WithTop ℝ))) ↔
      p.1 ∈ dom f ∧ f p.1 ≤ (p.2 : WithTop ℝ)
    rw [WithBot.coe_le_coe]
    exact ⟨fun h ↦ ⟨h.trans_lt (WithTop.coe_lt_top p.2), h⟩, And.right⟩
  have hclosed : LowerSemicontinuous F :=
    (lowerSemicontinuous_iff_isClosed_real_epigraph F).2 (hepi ▸ hf.isClosed_constrainedEpigraph)
  have hconvex : is_convex_function F := by
    apply (is_convex_function_iff_convex_real_epigraph F).2
    change Convex ℝ (realEpigraph F)
    rw [hepi]
    exact hf.convex_constrainedEpigraph
  have hdom : effective_domain F = dom f := by
    ext x
    change ((f x : WithBot (WithTop ℝ)) < ((⊤ : WithTop ℝ) : WithBot (WithTop ℝ))) ↔ f x < ⊤
    exact WithBot.coe_lt_coe
  have hcont := continuousOn_toReal_effective_domain hclosed hconvex
    (fun x _ ↦ WithBot.coe_ne_bot (a := f x))
  rw [hdom] at hcont
  refine hcont.congr ?_
  intro x hx
  change withTopRealPart f x = (withTopToEReal (f x)).toReal
  rw [← coe_withTopRealPart hx]
  exact (EReal.toReal_coe _).symm

namespace ERealFunction

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

-- Combine the convexity inequality along the segment from `x` to `y`, which bounds
-- the right limsup by `f x`, with lower semicontinuity of `f` and the fact that
-- `AffineMap.lineMap x y α → x` as `α ↓ 0` to obtain the matching lower liminf inequality.
/-- If `f` is lower semicontinuous and has a convex real-height epigraph, and if `x` and `y`
lie in the effective domain of `f`, then the values of `f` along the segment point
`x_α = (1 - α) • x + α • y = AffineMap.lineMap x y α` converge to `f x` as `α ↓ 0`. -/
theorem tendsto_lineMap_right_zero
    {f : H → Set.Ioi (⊥ : EReal)}
    (hf_lsc : LowerSemicontinuous (fun z : H ↦ (f z : EReal)))
    (hf_conv : Convex ℝ (realEpigraph (fun z : H ↦ (f z : EReal))))
    {x y : H} (hx : (f x : EReal) < ⊤) (hy : (f y : EReal) < ⊤) :
    Filter.Tendsto (fun α : ℝ ↦ (f (AffineMap.lineMap x y α) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (f x : EReal)) := by
  let u : ℝ → EReal := fun α ↦ (f (AffineMap.lineMap x y α) : EReal)
  let v : ℝ → EReal :=
    fun α ↦ (((1 - α : ℝ) : EReal) * (f x : EReal) + (α : EReal) * (f y : EReal))
  have hJ := (convex_epigraph_iff_jensen_on_dom (fun z : H ↦ (f z : EReal))).1 hf_conv
  -- Lower semicontinuity along the segment gives the textbook `liminf` lower bound.
  have hu_lsc : LowerSemicontinuous u := by
    exact hf_lsc.comp (AffineMap.lineMap_continuous (p := x) (q := y))
  have h_liminf : (f x : EReal) ≤ Filter.liminf u (𝓝[>] (0 : ℝ)) := by
    calc
      (f x : EReal) = u 0 := by simp [u]
      _ ≤ Filter.liminf u (𝓝 (0 : ℝ)) := (hu_lsc.lowerSemicontinuousAt 0).le_liminf
      _ ≤ Filter.liminf u (𝓝[>] (0 : ℝ)) :=
        Filter.liminf_le_liminf_of_le (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  -- Convexity gives an eventual Jensen majorant once the right-neighborhood lies inside `]0,1[`.
  have hα_pos : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    exact (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hα_lt_one : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α < 1 := by
    exact nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have huv : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), u α ≤ v α := by
    filter_upwards [hα_pos, hα_lt_one] with α hα_pos hα_lt_one
    simpa [u, v, AffineMap.lineMap_apply_module, add_comm, mul_comm] using
      hJ (mem_effective_domain.mpr hy) (mem_effective_domain.mpr hx) hα_pos hα_lt_one
  -- The affine majorant is finite, so we rewrite it through `toReal` and use ordinary continuity.
  have hx_ne_top : (f x : EReal) ≠ ⊤ := ne_of_lt hx
  have hy_ne_top : (f y : EReal) ≠ ⊤ := ne_of_lt hy
  have hx_ne_bot : (f x : EReal) ≠ ⊥ :=
    ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hy_ne_bot : (f y : EReal) ≠ ⊥ :=
    ne_of_gt (show (⊥ : EReal) < (f y : EReal) from (f y).2)
  have hv_real : Filter.Tendsto
      (fun α : ℝ ↦ AffineMap.lineMap (f x : EReal).toReal (f y : EReal).toReal α)
      (𝓝[>] (0 : ℝ)) (𝓝 ((f x : EReal).toReal)) := by
    simpa using
      (((AffineMap.lineMap_continuous (p := (f x : EReal).toReal)
          (q := (f y : EReal).toReal)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hv_tendsto_coe : Filter.Tendsto
      (fun α : ℝ ↦ ((AffineMap.lineMap (f x : EReal).toReal (f y : EReal).toReal α : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (f x : EReal)) := by
    have hcoe : Filter.Tendsto
        (fun t : ℝ ↦ (t : EReal)) (𝓝 ((f x : EReal).toReal)) (𝓝 (f x : EReal)) := by
      simpa [EReal.coe_toReal hx_ne_top hx_ne_bot] using
        (continuous_coe_real_ereal.tendsto ((f x : EReal).toReal))
    exact hcoe.comp hv_real
  have hv_eq : ∀ α : ℝ,
      v α = ((AffineMap.lineMap (f x : EReal).toReal (f y : EReal).toReal α : ℝ) : EReal) := by
    intro α
    simp [v, AffineMap.lineMap_apply_module, smul_eq_mul, EReal.coe_toReal hx_ne_top hx_ne_bot,
      EReal.coe_toReal hy_ne_top hy_ne_bot, add_comm, mul_comm]
  have hv_tendsto : Filter.Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (f x : EReal)) := by
    exact Filter.Tendsto.congr (fun α ↦ (hv_eq α).symm) hv_tendsto_coe
  -- Squeezing the `liminf` and `limsup` completes the convergence statement.
  have h_limsup : Filter.limsup u (𝓝[>] (0 : ℝ)) ≤ (f x : EReal) := by
    calc
      Filter.limsup u (𝓝[>] (0 : ℝ)) ≤ Filter.limsup v (𝓝[>] (0 : ℝ)) :=
        Filter.limsup_le_limsup huv
      _ = (f x : EReal) := hv_tendsto.limsup_eq
  exact tendsto_of_le_liminf_of_limsup_le h_liminf h_limsup

end ERealFunction

/-- Extend convexity to the closure under continuity. -/
lemma ConvexOn.closure_of_continuousOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    {C : Set E} {f : E → ℝ} (hconv : ConvexOn ℝ C f)
    (hcont : ContinuousOn f (closure C)) :
    ConvexOn ℝ (closure C) f := by
  classical
  have hC : Convex ℝ (closure C) := by
    intro x hx y hy a b ha hb hab
    exact map_mem_closure₂ (f := fun x y : E => a • x + b • y)
      ((continuous_fst.const_smul a).add (continuous_snd.const_smul b))
      hx hy (fun _ hx' _ hy' => hconv.1 hx' hy' ha hb hab)
  refine ⟨hC, ?_⟩
  intro x hx y hy a b ha hb hab
  let s : Set (E × E) := C ×ˢ C
  let F : (E × E) → Real :=
    fun p => f (a • p.1 + b • p.2)
  let G : (E × E) → Real :=
    fun p => a • f p.1 + b • f p.2
  have hineq : ∀ p ∈ s, F p ≤ G p := by
    intro p hp
    rcases hp with ⟨hxC, hyC⟩
    exact hconv.2 hxC hyC ha hb hab
  have hfst : Set.MapsTo Prod.fst (closure s) (closure C) := by
    intro p hp
    have hp' : p ∈ closure C ×ˢ closure C := by
      simpa [s, closure_prod_eq] using hp
    exact hp'.1
  have hsnd : Set.MapsTo Prod.snd (closure s) (closure C) := by
    intro p hp
    have hp' : p ∈ closure C ×ˢ closure C := by
      simpa [s, closure_prod_eq] using hp
    exact hp'.2
  have hcomb_map :
      Set.MapsTo (fun p : E × E => a • p.1 + b • p.2)
        (closure s) (closure C) := by
    intro p hp
    have hp' : p ∈ closure C ×ˢ closure C := by
      simpa [s, closure_prod_eq] using hp
    exact hC hp'.1 hp'.2 ha hb hab
  have hcont_combo :
      ContinuousOn (fun p : E × E => a • p.1 + b • p.2)
        (closure s) :=
    ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)).continuousOn
  have hcont_F : ContinuousOn F (closure s) :=
    hcont.comp hcont_combo hcomb_map
  have hcont_fst : ContinuousOn (fun p : E × E => f p.1) (closure s) :=
    hcont.comp continuous_fst.continuousOn hfst
  have hcont_snd : ContinuousOn (fun p : E × E => f p.2) (closure s) :=
    hcont.comp continuous_snd.continuousOn hsnd
  have hcont_G : ContinuousOn G (closure s) := by
    have hcont_a :
        ContinuousOn (fun _ : E × E => a) (closure s) :=
      continuousOn_const
    have hcont_b :
        ContinuousOn (fun _ : E × E => b) (closure s) :=
      continuousOn_const
    have hcont_a_smul :
        ContinuousOn (fun p : E × E => a • f p.1) (closure s) :=
      hcont_a.smul hcont_fst
    have hcont_b_smul :
        ContinuousOn (fun p : E × E => b • f p.2) (closure s) :=
      hcont_b.smul hcont_snd
    simpa only [G, Pi.add_def] using hcont_a_smul.add hcont_b_smul
  have hxy : (x, y) ∈ closure s := by
    have hxy' : (x, y) ∈ closure C ×ˢ closure C := by
      exact ⟨hx, hy⟩
    simpa [s, closure_prod_eq] using hxy'
  have hle : F (x, y) ≤ G (x, y) :=
    le_on_closure (s := s) hineq hcont_F hcont_G hxy
  simpa [F, G] using hle
