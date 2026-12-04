/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Xinyi Guo, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Convex.Slope
public import ReasLib.Analysis.Convex.Lipschitz
import ReasLib.Topology.Baire
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.GammaZero
public import ReasLib.Analysis.Convex.Set
import ReasLib.Analysis.Convex.Topology
public import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Topology.Order.OrderClosed
import ReasLib.Topology.Instances.EReal.Function

/-!
# Continuity of convex functions

Real-valued convex functions in finite dimension are continuous on the
relative interior of their convex domain. On the real line, proper lower
semicontinuous convex functions are continuous relative to their entire
effective domain, including any endpoints in it. For convex functions on
Baire normed spaces, a local upper bound, lower semicontinuity, or finite
dimensionality ensures continuity on the interior of the effective domain.

The module also studies limits along segments between finite points.
These limits preserve the infimum on passing to the closure of a convex
set whose interior meets the effective domain, and give uniqueness from
the restriction to the open upper half-space under suitable domain
conditions. Convexity itself extends to a closure when the function is
continuous there.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2nd ed., 2017), Chapters 8, 9, and 11.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 4 and 7.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 1.
-/

@[expose] public section

open scoped Topology WithTopConvexAnalysis

universe u

/-- A real-valued function convex on an entire finite-dimensional real inner product space is
continuous. -/
theorem ConvexOn.continuous_univ
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (f : H → ℝ) (hconv : ConvexOn ℝ Set.univ f) :
    Continuous f := by
  -- Finite-dimensional convexity gives local Lipschitz continuity.
  have hloc : LocallyLipschitz f := hconv.locallyLipschitz
  exact hloc.continuous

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

/-- The real-valued representative of a function in `Γ₀(ℝ)` is continuous relative to its
entire effective domain, including any endpoints that belong to the domain. -/
theorem continuousOn_toReal_effectiveDomain_of_mem_gammaZero
    {f : ℝ → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(ℝ)) :
    ContinuousOn (fun x : ℝ ↦ (f x : EReal).toReal) (effectiveDomain f) :=
  continuousOn_toReal_effective_domain (f := f.asEReal) (mem_gammaZero_iff.mp hf).1
    (convex_epigraph_asEReal_of_mem_gammaZero hf) (fun x _ ↦ (f x).property.ne')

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

/-- A function in `Γ₀(H)` has the same extended-real infimum on a convex set `C` and on
its closure if its effective domain meets the interior of `C`. -/
theorem sInf_image_closure_eq_of_mem_gammaZero
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {C : Set H} (hC : Convex ℝ C)
    (hinter : (effectiveDomain f ∩ interior C).Nonempty) :
    sInf (f.asEReal '' closure C) = sInf (f.asEReal '' C) := by
  rcases hinter with ⟨x₁, hx₁dom, hx₁int⟩
  refine le_antisymm (sInf_le_sInf (Set.image_mono subset_closure)) (le_sInf ?_)
  rintro _ ⟨x₀, hx₀closure, rfl⟩
  by_cases hx₀dom : x₀ ∈ effectiveDomain f
  · have htendsto :=
      tendsto_lineMap_right_zero (mem_gammaZero_iff.mp hf).1
        (convex_epigraph_asEReal_of_mem_gammaZero hf)
        (mem_effectiveDomain_iff.mp hx₀dom) (mem_effectiveDomain_iff.mp hx₁dom)
    have hα_pos : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := self_mem_nhdsWithin
    have hα_lt_one : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    apply ge_of_tendsto htendsto
    filter_upwards [hα_pos, hα_lt_one] with α hpos hlt
    have hline : AffineMap.lineMap x₁ x₀ (1 - α) ∈ interior C :=
      hC.lineMap_mem_interior_of_mem_Ico hx₁int hx₀closure
        ⟨sub_nonneg.mpr hlt.le, sub_lt_self _ hpos⟩
    rw [AffineMap.lineMap_apply_one_sub] at hline
    exact sInf_le (Set.mem_image_of_mem f.asEReal (interior_subset hline))
  · have htop : f.asEReal x₀ = ⊤ :=
      top_unique (not_lt.mp (fun h ↦ hx₀dom (mem_effectiveDomain_iff.mpr h)))
    rw [htop]
    exact le_top

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
/-- If the effective domain lies in the closed upper half-space, the function takes the value
`⊤` at every point with negative second coordinate. -/
private lemma value_eq_top_of_neg_snd_of_effectiveDomain_subset_closedUpperHalfSpace
    {φ : H × ℝ → Set.Ioi (⊥ : EReal)}
    (hdomφ : effectiveDomain φ ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ))
    {x : H} {t : ℝ} (ht : t < 0) :
    (φ (x, t) : EReal) = ⊤ := by
  apply (not_mem_effective_domain_iff (f := φ.asEReal) (x := (x, t))).mp
  intro hmem
  exact (not_lt_of_ge (hdomφ hmem).2) ht

/-- For two `Γ₀(H × ℝ)` functions agreeing on the open upper half-space and finite at a
common point there, a finite boundary value of the first function is also the boundary value
of the second. -/
private lemma boundary_value_eq_of_mem_effectiveDomain
    {f g : H × ℝ → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H × ℝ)) (hg : g ∈ Γ₀(H × ℝ))
    (heq : Set.EqOn f g (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    {x y : H} {η : ℝ}
    (hyf : (y, η) ∈ effectiveDomain f) (hyg : (y, η) ∈ effectiveDomain g) (hη : 0 < η)
    (hx : (x, (0 : ℝ)) ∈ effectiveDomain f) :
    (g (x, 0) : EReal) < ⊤ ∧ (f (x, 0) : EReal) = (g (x, 0) : EReal) := by
  let line : ℝ → H × ℝ := fun α ↦ AffineMap.lineMap (x, (0 : ℝ)) (y, η) α
  have hx_finite : (f (x, 0) : EReal) < ⊤ := mem_effectiveDomain_iff.mp hx
  have hyf_finite : (f (y, η) : EReal) < ⊤ := mem_effectiveDomain_iff.mp hyf
  have hyg_finite : (g (y, η) : EReal) < ⊤ := mem_effectiveDomain_iff.mp hyg
  -- The segment values converge to the finite boundary value of `f`.
  have hf_tendsto :
      Filter.Tendsto (fun α : ℝ ↦ (f (line α) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (f (x, 0) : EReal)) := by
    simpa [line] using
      (tendsto_lineMap_right_zero
        (f := f) hf.1 (convex_epigraph_asEReal_of_mem_gammaZero hf)
        (x := (x, (0 : ℝ))) (y := (y, η)) hx_finite hyf_finite)
  have hline_eq :
      Set.EqOn
        (fun α : ℝ ↦ (f (line α) : EReal))
        (fun α : ℝ ↦ (g (line α) : EReal))
        (Set.Ioi (0 : ℝ)) := by
    intro α hα
    have hline_mem : line α ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      have hηα : 0 < η * α := mul_pos hη hα
      simp [line, AffineMap.lineMap_apply_module, Set.mem_prod, Set.mem_univ, hηα, mul_comm]
    simpa using congrArg (fun z : Set.Ioi (⊥ : EReal) ↦ (z : EReal)) (heq hline_mem)
  -- On the open upper half-space the two segment traces coincide, so `g` has the same right-limit.
  have hg_to_f_tendsto :
      Filter.Tendsto (fun α : ℝ ↦ (g (line α) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (f (x, 0) : EReal)) :=
    Filter.Tendsto.congr' (hline_eq.eventuallyEq_of_mem self_mem_nhdsWithin) hf_tendsto
  have hg_line_lsc : LowerSemicontinuous (fun α : ℝ ↦ (g (line α) : EReal)) := by
    -- Lower semicontinuity is preserved by the continuous line map.
    exact hg.1.comp (AffineMap.lineMap_continuous (p := (x, (0 : ℝ))) (q := (y, η)))
  have hg_le_liminf :
      (g (x, 0) : EReal) ≤ Filter.liminf (fun α : ℝ ↦ (g (line α) : EReal)) (𝓝[>] (0 : ℝ)) := by
    -- Lower semicontinuity compares the boundary value with the right-hand liminf.
    calc
      (g (x, 0) : EReal) = (fun α : ℝ ↦ (g (line α) : EReal)) 0 := by
        simp [line]
      _ ≤ Filter.liminf (fun α : ℝ ↦ (g (line α) : EReal)) (𝓝 (0 : ℝ)) :=
        (hg_line_lsc.lowerSemicontinuousAt 0).le_liminf
      _ ≤ Filter.liminf (fun α : ℝ ↦ (g (line α) : EReal)) (𝓝[>] (0 : ℝ)) :=
        Filter.liminf_le_liminf_of_le
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hgx_le_hfx : (g (x, 0) : EReal) ≤ (f (x, 0) : EReal) := by
    calc
      (g (x, 0) : EReal) ≤ Filter.liminf (fun α : ℝ ↦ (g (line α) : EReal)) (𝓝[>] (0 : ℝ)) :=
        hg_le_liminf
      _ = (f (x, 0) : EReal) := by
        simpa using hg_to_f_tendsto.liminf_eq
  have hxg : (x, (0 : ℝ)) ∈ effectiveDomain g := by
    -- The finite right-limit forces the boundary value of `g` to be finite as well.
    rw [mem_effectiveDomain_iff]
    exact lt_of_le_of_lt hgx_le_hfx hx_finite
  have hg_tendsto :
      Filter.Tendsto (fun α : ℝ ↦ (g (line α) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (g (x, 0) : EReal)) := by
    -- Finiteness at the boundary lets us apply the same segment limit to `g`.
    simpa [line] using
      (tendsto_lineMap_right_zero
        (f := g) hg.1 (convex_epigraph_asEReal_of_mem_gammaZero hg)
        (x := (x, (0 : ℝ))) (y := (y, η))
        (mem_effectiveDomain_iff.mp hxg) hyg_finite)
  have hboundary_eq : (g (x, 0) : EReal) = (f (x, 0) : EReal) :=
    tendsto_nhds_unique hg_tendsto hg_to_f_tendsto
  exact ⟨mem_effectiveDomain_iff.mp hxg, hboundary_eq.symm⟩

/-- Two `Γ₀(H × ℝ)` functions that agree on the open upper half-space and are finite at a
common point there also agree on the boundary slice `H × {0}`. -/
private lemma eq_on_boundary_of_eqOn_openUpperHalfSpace
    {f g : H × ℝ → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H × ℝ)) (hg : g ∈ Γ₀(H × ℝ))
    (heq : Set.EqOn f g (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hproper :
      (effectiveDomain f ∩ (Set.univ ×ˢ Set.Ioi (0 : ℝ))).Nonempty) :
    ∀ x : H, (f (x, 0) : EReal) = (g (x, 0) : EReal) := by
  rcases hproper with ⟨⟨y, η⟩, hyf, hy_open⟩
  have hη : 0 < η := by
    simpa [Set.mem_prod, Set.mem_univ] using hy_open
  have hy_val_eq : (f (y, η) : EReal) = (g (y, η) : EReal) := by
    simpa using congrArg (fun z : Set.Ioi (⊥ : EReal) ↦ (z : EReal)) (heq hy_open)
  have hyg : (y, η) ∈ effectiveDomain g := by
    -- The positive witness stays finite for `g` because `f` and `g` agree there.
    rw [mem_effectiveDomain_iff]
    simpa [hy_val_eq] using (mem_effectiveDomain_iff.mp hyf)
  intro x
  by_cases hxf : (x, (0 : ℝ)) ∈ effectiveDomain f
  · -- Apply the finite-boundary comparison directly to `f`.
    exact (boundary_value_eq_of_mem_effectiveDomain hf hg heq hyf hyg hη hxf).2
  · by_cases hxg : (x, (0 : ℝ)) ∈ effectiveDomain g
    · -- Symmetry reduces the mixed case to the previous step and contradicts `x ∉ dom f`.
      have hswap :=
        boundary_value_eq_of_mem_effectiveDomain
          (f := g) (g := f) hg hf heq.symm hyg hyf hη hxg
      exact False.elim (hxf (mem_effectiveDomain_iff.mpr hswap.1))
    · -- Outside both effective domains, both extended values must be `⊤`.
      have hf_top : (f (x, 0) : EReal) = ⊤ :=
        (not_mem_effective_domain_iff (f := f.asEReal)).mp hxf
      have hg_top : (g (x, 0) : EReal) = ⊤ :=
        (not_mem_effective_domain_iff (f := g.asEReal)).mp hxg
      rw [hf_top, hg_top]

/-- Two functions in `Γ₀(H × ℝ)` whose effective domains lie in the closed upper half-space
are equal if they agree on the open upper half-space and their common restriction has a finite
value there. -/
theorem eq_of_eqOn_openUpperHalfSpace
    {f g : H × ℝ → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H × ℝ)) (hg : g ∈ Γ₀(H × ℝ))
    (hdom :
      effectiveDomain f ∪ effectiveDomain g ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ))
    (heq : Set.EqOn f g (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hproper :
      (effectiveDomain f ∩ (Set.univ ×ˢ Set.Ioi (0 : ℝ))).Nonempty) :
    f = g := by
  have hdomf : effectiveDomain f ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) := by
    intro p hp
    exact hdom (Or.inl hp)
  have hdomg : effectiveDomain g ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) := by
    intro p hp
    exact hdom (Or.inr hp)
  have hboundary :
      ∀ x : H, (f (x, 0) : EReal) = (g (x, 0) : EReal) :=
    eq_on_boundary_of_eqOn_openUpperHalfSpace hf hg heq hproper
  funext p
  rcases p with ⟨x, t⟩
  apply Subtype.ext
  by_cases hpos : 0 < t
  · -- The given equality hypothesis already covers the open upper half-space.
    have hp_mem : (x, t) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      simpa [Set.mem_prod, Set.mem_univ] using hpos
    simpa using congrArg (fun z : Set.Ioi (⊥ : EReal) ↦ (z : EReal)) (heq hp_mem)
  · by_cases hzero : t = 0
    · -- The boundary slice was settled by the auxiliary lemma above.
      simpa [hzero] using hboundary x
    · -- Below the boundary, domain containment forces both values to be `⊤`.
      have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
      rw [value_eq_top_of_neg_snd_of_effectiveDomain_subset_closedUpperHalfSpace hdomf hneg,
        value_eq_top_of_neg_snd_of_effectiveDomain_subset_closedUpperHalfSpace hdomg hneg]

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

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real part of an everywhere finite convex extended-real function is convex on the
whole space. -/
private lemma convexOn_toReal_of_isConvex_realValued
    (g : E → EReal) (hg_convex : is_convex_function g)
    (hreal : ∀ x, ∃ r : ℝ, g x = (r : EReal)) :
    ConvexOn ℝ Set.univ (fun x ↦ (g x).toReal) := by
  -- The real-valued hypothesis removes `⊥` and identifies the effective domain with `univ`.
  have hg_ne_bot : ∀ x, g x ≠ ⊥ := by
    intro x
    rcases hreal x with ⟨r, hr⟩
    rw [hr]
    exact EReal.coe_ne_bot r
  have hdom : effective_domain g = Set.univ := by
    ext x
    constructor
    · intro hx
      simp
    · intro hx
      refine mem_effective_domain.mpr ?_
      rcases hreal x with ⟨r, hr⟩
      rw [hr]
      exact EReal.coe_lt_top r
  have hg_convex_dom : ConvexOn ℝ (effective_domain g) (fun x ↦ (g x).toReal) := by
    exact convexOn_toReal_of_is_convex_function hg_convex (fun x _ ↦ hg_ne_bot x)
  simpa [hdom] using hg_convex_dom

variable [FiniteDimensional ℝ E]

/-- An everywhere finite convex extended-real function on a finite-dimensional real
normed space is lower semicontinuous. -/
theorem lowerSemicontinuous_of_isConvex_realValued
    (g : E → EReal) (hg_convex : is_convex_function g)
    (hreal : ∀ x, ∃ r : ℝ, g x = (r : EReal)) :
    LowerSemicontinuous g := by
  let gReal : E → ℝ := fun x ↦ (g x).toReal
  have hgReal_convex : ConvexOn ℝ Set.univ gReal := by
    simpa [gReal] using convexOn_toReal_of_isConvex_realValued g hg_convex hreal
  have hgReal_cont : Continuous gReal := by
    simpa [gReal, continuousOn_univ] using ConvexOn.continuousOn isOpen_univ hgReal_convex
  have hg_eq : g = gReal.toEReal := by
    simpa [gReal] using Function.eq_toEReal_toReal_of_realValued g hreal
  -- Transfer lower semicontinuity through the continuous real-valued model.
  rw [hg_eq]
  exact Function.toEReal_lowerSemicontinuous_of_continuous hgReal_cont

end

namespace ERealFunction
open Set

/-- A lower semicontinuous function with interior finite domain is bounded above on some ball. -/
theorem exists_ball_sSup_lt_top_of_lowerSemicontinuous {H : Type*} [PseudoMetricSpace H] [BaireSpace H]
    (f : H → Set.Ioi (⊥ : EReal))
    (hlsc : LowerSemicontinuous (fun x : H ↦ (f x : EReal)))
    {x : H} (hx : x ∈ interior (effectiveDomain f)) :
    ∃ x₀ : H, ∃ ρ : ℝ, 0 < ρ ∧
      sSup ((fun y : H ↦ (f y : EReal)) '' Metric.ball x₀ ρ) < ⊤ := by
  let C : ℕ → Set H := fun n ↦ {y : H | (f y : EReal) ≤ ((n : ℝ) : EReal)}
  have hclosed : ∀ n, IsClosed (C n) := by
    -- Lower semicontinuity makes each lower level set closed.
    intro n
    simpa [C] using! hlsc.isClosed_preimage (((n : ℝ) : EReal))
  have hcover : effectiveDomain f = ⋃ n, C n := effective_domain_eq_iUnion_realSublevelSet_nat (fun x => (f x : EReal))
  have hx_closure : x ∈ closure (⋃ n : ℕ, interior (C n)) := by
    -- Ursescu's lemma transfers nonempty interior from the domain to one lower level set.
    rw [closure_iUnion_interior_eq_closure_interior_iUnion_of_isClosed C hclosed, ← hcover]
    exact subset_closure hx
  have hnonempty : (⋃ n : ℕ, interior (C n)).Nonempty := by
    by_contra hempty
    have hempty_eq : (⋃ n : ℕ, interior (C n)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have : x ∈ closure (∅ : Set H) := by
      simpa [hempty_eq] using hx_closure
    have : False := by
      simpa using this
    exact this.elim
  rcases hnonempty with ⟨x₀, hx₀⟩
  rcases mem_iUnion.mp hx₀ with ⟨n, hn⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hn) with ⟨ρ, hρ, hball⟩
  refine ⟨x₀, ρ, hρ, ?_⟩
  -- A ball contained in `C n` has all values bounded above by the finite level `n`.
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top (n : ℝ))
  refine sSup_le ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hball hy


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem exists_local_domain_continuity_of_finiteSupBall
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x₀ : H}
    (hfinite : ∃ ρ > 0, sSup ((fun y : H ↦ (f y : EReal)) '' Metric.ball x₀ ρ) < ⊤)
    {x : H} (hx : x ∈ interior (effectiveDomain f)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ effectiveDomain f ∧
      ContinuousAt (fun y ↦ (f y : EReal).toReal) x := by
  -- Theorem 8.38 upgrades a finite-sup ball to a local Lipschitz estimate on the full interior of
  -- the effective domain.
  rcases exists_lipschitzOnWith_toReal_ball_of_sSup_lt_top (x₀ := x₀) f hconv hfinite x hx
    with ⟨β, ρ, hρ, hball, hLip⟩
  refine ⟨ρ, hρ, hball, ?_⟩
  exact hLip.continuousOn.continuousAt (Metric.ball_mem_nhds x hρ)


/-- For a convex function, continuity on a finite-domain neighborhood characterizes interior points under a local upper bound, lower semicontinuity, or finite dimensionality. -/
theorem IsConvexOn.continuityPoints_toReal_eq_interior_effectiveDomain
    [BaireSpace H] {f : H → Set.Ioi (⊥ : EReal)}
    (hconv : IsConvexOn f (effectiveDomain f))
    (h :
      (∃ x : H, ∃ ρ : ℝ, 0 < ρ ∧
        sSup ((fun y : H ↦ (f y : EReal)) '' Metric.ball x ρ) < ⊤) ∨
      LowerSemicontinuous (fun x : H ↦ (f x : EReal)) ∨
      FiniteDimensional ℝ H) :
    {x : H | ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ effectiveDomain f ∧
      ContinuousAt (fun y : H ↦ (f y : EReal).toReal) x} = interior (effectiveDomain f) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨ρ, hρ, hball, hcont⟩
    -- A neighborhood ball contained in the effective domain is exactly the interior witness.
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds x hρ) hball
  · intro hx
    rcases h with hfinite | hlsc | hfd
    · rcases hfinite with ⟨x₀, ρ₀, hρ₀, hsup₀⟩
      -- Branch (i): invoke Theorem 8.38 directly from the given finite-sup ball.
      exact exists_local_domain_continuity_of_finiteSupBall f hconv ⟨ρ₀, hρ₀, hsup₀⟩ hx
    · rcases exists_ball_sSup_lt_top_of_lowerSemicontinuous f hlsc hx with ⟨x₀, ρ₀, hρ₀, hsup₀⟩
      -- Branch (ii): reduce lower semicontinuity to branch (i) through a lower level set.
      exact exists_local_domain_continuity_of_finiteSupBall f hconv ⟨ρ₀, hρ₀, hsup₀⟩ hx
    · rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ρ, hρ, hball⟩
      refine ⟨ρ, hρ, hball, ?_⟩
      -- Branch (iii): finite-dimensional convex real functions are continuous on the interior of
      -- their convex domain, so the repaired local-domain continuity statement follows directly.
      have hcontOn : ContinuousOn (fun y ↦ (f y : EReal).toReal) (interior (effectiveDomain f)) := by
        exact (_root_.ConvexOn.continuousOn_interior hconv.toReal_convexOn_effectiveDomain)
      exact hcontOn.continuousAt (isOpen_interior.mem_nhds hx)

/-- At a point of an open effective domain, continuity of the finite real representative
implies continuity of the original extended-real-valued function. -/
theorem continuousAt_asEReal_of_continuousAt_toReal
    {X : Type*} [NormedAddCommGroup X] (f : X → Set.Ioi (⊥ : EReal))
    (hopen : IsOpen (effectiveDomain f))
    {x : X} (hx : x ∈ effectiveDomain f)
    (hcont : ContinuousAt (fun y : X ↦ (f y : EReal).toReal) x) :
    ContinuousAt f.asEReal x := by
  let G : X → EReal := ((↑) : ℝ → EReal) ∘ fun y ↦ (f y : EReal).toReal
  have hGcont : ContinuousAt G x := continuous_coe_real_ereal.continuousAt.comp hcont
  have hEq : G =ᶠ[𝓝 x] f.asEReal := by
    -- Inside the open effective domain, coercing `toReal` back to `EReal` is exact.
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy_top : (f y : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hy)
    have hy_bot : (f y : EReal) ≠ ⊥ := ne_of_gt (f y).2
    exact EReal.coe_toReal hy_top hy_bot
  exact hGcont.congr hEq

end ERealFunction

/-- A real-valued function convex on C in a finite-dimensional real normed space is
continuous on the interior of C relative to its affine span. -/
theorem ConvexOn.continuousOn_intrinsicInterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {g : E → ℝ} (hg : ConvexOn ℝ C g) :
    ContinuousOn g (intrinsicInterior ℝ C) :=
  hg.locallyLipschitzOn_intrinsicInterior.continuousOn
