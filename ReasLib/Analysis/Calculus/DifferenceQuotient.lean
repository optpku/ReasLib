/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Order.LeftRight

/-!
# Difference quotients and differentiability

For real functions, the limit of the difference quotient on a punctured
neighborhood characterizes the ordinary derivative. The set-indexed
formulation adds membership at the base point and gives a derivative
function on the subtype. The absolute-value function gives opposite
secant slopes on either side of zero.

For normed-space-valued curves, two one-sided sublinear bounds on the
secant defect imply differentiability. Limits of bounded continuous
secant families can also yield a continuous derivative field. Over a
nontrivially normed field, the extended slope `dslope` gives a derivative
criterion using the full neighborhood of zero.
-/

@[expose] public section

open Filter Topology

namespace Real

/-- The real difference quotient of `f` at `c` evaluated at `x`. -/
noncomputable def differenceQuotient (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  (f x - f c) / (x - c)

/-- A real function is differentiable at a point belonging to a set when its
punctured difference quotient has a limit along the ambient real line. -/
def DifferentiableAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  c ∈ I ∧
    ∃ L : ℝ,
      Tendsto (fun x => differenceQuotient f c x)
        (nhdsWithin c {x | x ≠ c}) (𝓝 L)

/-- The derivative value selected from an existing difference-quotient limit. -/
noncomputable def derivativeAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) : ℝ :=
  Classical.choose h.2

/-- Existence of an ambient difference-quotient limit at a point of a set is
equivalent to membership together with existence of a derivative. -/
lemma differentiableAtOn_iff_hasDerivAt {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAtOn I f c ↔ c ∈ I ∧ ∃ L : ℝ, HasDerivAt f L c := by
  constructor
  · rintro ⟨hcI, L, hL⟩
    refine ⟨hcI, L, ?_⟩
    apply (hasDerivAt_iff_tendsto_slope).2
    simpa [slope_fun_def_field] using! hL
  · rintro ⟨hcI, L, hL⟩
    refine ⟨hcI, L, ?_⟩
    have hL' : Tendsto (slope f c) (𝓝[≠] c) (𝓝 L) :=
      (hasDerivAt_iff_tendsto_slope).1 hL
    simpa [slope_fun_def_field] using! hL'

/-- The selected derivative is the limit of the original punctured quotient. -/
lemma derivativeAtOn_spec (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) :
    Tendsto (fun x => differenceQuotient f c x)
      (nhdsWithin c {x | x ≠ c}) (𝓝 (derivativeAtOn I f c h)) :=
  Classical.choose_spec h.2

/-- The selected difference-quotient limit is a derivative of the function. -/
lemma hasDerivAt_derivativeAtOn (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) :
    HasDerivAt f (derivativeAtOn I f c h) c := by
  apply hasDerivAt_iff_tendsto_slope.2
  simpa [slope_fun_def_field] using! derivativeAtOn_spec I f c h

/-- The derivative selected from a difference-quotient limit equals `deriv`. -/
lemma derivativeAtOn_eq_deriv (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DifferentiableAtOn I f c) :
    derivativeAtOn I f c h = deriv f c :=
  (hasDerivAt_derivativeAtOn I f c h).deriv.symm

/-- Ambient difference-quotient differentiability on a set is membership
together with differentiability at the point. -/
lemma differentiableAtOn_iff {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAtOn I f c ↔ c ∈ I ∧ DifferentiableAt ℝ f c := by
  rw [differentiableAtOn_iff_hasDerivAt]
  constructor
  · rintro ⟨hcI, L, hL⟩
    exact ⟨hcI, hL.differentiableAt⟩
  · rintro ⟨hcI, hf⟩
    exact ⟨hcI, deriv f c, hf.hasDerivAt⟩

/-- A function with an ambient derivative at every point of a set has a
derivative function on that set's subtype. -/
noncomputable def derivativeOn (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) : I → ℝ :=
  fun x => derivativeAtOn I f x.1 (h x.1 x.property)

/-- Evaluation of the derivative function is the pointwise selected derivative. -/
lemma derivativeOn_apply (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) (x : I) :
    derivativeOn I f h x = derivativeAtOn I f x.1 (h x.1 x.property) := rfl

/-- The subtype derivative function is the restriction of `deriv` to the set. -/
lemma derivativeOn_eq_deriv (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, DifferentiableAtOn I f c) :
    derivativeOn I f h = fun x : I => deriv f x := by
  funext x
  exact derivativeAtOn_eq_deriv I f x.1 (h x.1 x.property)

/-- The slope of the absolute-value function from zero to a positive point is one. -/
lemma slope_abs_zero_pos {x : ℝ} (hx : 0 < x) :
    slope (fun x : ℝ => |x|) 0 x = 1 := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  simp [slope_def_field, abs_zero, abs_of_pos hx, hx_ne]

/-- The slope of the absolute-value function from zero to a negative point is minus one. -/
lemma slope_abs_zero_neg {x : ℝ} (hx : x < 0) :
    slope (fun x : ℝ => |x|) 0 x = -1 := by
  have hx_ne : x ≠ 0 := ne_of_lt hx
  have hx_div : (-x) / x = -1 := by
    have hx_self : x / x = (1 : ℝ) := by simpa using div_self hx_ne
    simp [neg_div, hx_self]
  simp [slope_def_field, abs_zero, abs_of_neg hx, hx_div]

/-- The difference quotient of absolute value from zero at a positive point is one. -/
lemma differenceQuotient_abs_pos {x : ℝ} (hx : 0 < x) :
    differenceQuotient (fun x : ℝ => |x|) 0 x = 1 := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  simp [differenceQuotient, abs_zero, abs_of_pos hx, hx_ne]

/-- The difference quotient of absolute value from zero at a negative point is minus one. -/
lemma differenceQuotient_abs_neg {x : ℝ} (hx : x < 0) :
    differenceQuotient (fun x : ℝ => |x|) 0 x = -1 := by
  have hx_ne : x ≠ 0 := ne_of_lt hx
  have hx_div : (-x) / x = -1 := by
    have hx_self : x / x = (1 : ℝ) := by simpa using div_self hx_ne
    simp [neg_div, hx_self]
  simp [differenceQuotient, abs_zero, abs_of_neg hx, hx_div]

end Real

noncomputable section

open scoped NNReal Topology
open Filter Set

namespace LocalInvariantGraph

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## From one-sided sublinear envelopes to a two-sided derivative.

The radius envelope produces a sublinear bound `∀ε>0 ∃δ>0 ∀x∈(0,δ), F x ≤ ε·x` only on the
positive side.  Applying it to the defect `g(u₀+t) − g u₀ − t•v` for `t>0` and to its mirror
for `t<0` gives the full two-sided little-o characterization of `HasDerivAt g v u₀`. -/

/-- A two-sided sublinear bound on the secant defect yields `HasDerivAt`.  The two
hypotheses are exactly the positive- and negative-increment envelope outputs (each phrased as
an eventual bound on the one-sided neighborhood filter). -/
theorem hasDerivAt_of_eventually_le_pos_neg
    (g : ℝ → X) (v : X) (u₀ : ℝ)
    (hpos : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖g (u₀ + t) - g u₀ - t • v‖ ≤ ε * t)
    (hneg : ∀ ε > 0, ∀ᶠ t in 𝓝[<] (0 : ℝ),
      ‖g (u₀ + t) - g u₀ - t • v‖ ≤ ε * (-t)) :
    HasDerivAt g v u₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Assemble the eventual bound on `𝓝 0` from the two one-sided branches (the point `0` is
  -- absorbed because the defect vanishes there).
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖g (u₀ + t) - g u₀ - t • v‖ ≤ c * ‖t‖ := by
    rw [← nhdsLT_sup_nhdsGT, Filter.eventually_sup]
    refine ⟨?_, ?_⟩
    · -- negative side: `‖t‖ = -t`.
      filter_upwards [hneg c hc, self_mem_nhdsWithin] with t ht htneg
      have htlt : t < 0 := htneg
      rw [Real.norm_eq_abs, abs_of_neg htlt]
      exact ht
    · -- positive side: `‖t‖ = t`.
      filter_upwards [hpos c hc, self_mem_nhdsWithin] with t ht htpos
      have htgt : 0 < t := htpos
      rw [Real.norm_eq_abs, abs_of_pos htgt]
      exact ht
  -- Extend from the punctured neighborhood to `𝓝 0`; at `t = 0` the bound is `0 ≤ 0`.
  have hpure : ∀ᶠ t in pure (0 : ℝ),
      ‖g (u₀ + t) - g u₀ - t • v‖ ≤ c * ‖t‖ := by
    simp
  rw [← nhdsNE_sup_pure]
  rw [Filter.eventually_sup]
  exact ⟨hbound, hpure⟩

/-- Positive and negative secant-defect bounds with explicit positive radii imply
that `g` has derivative `v` at `u₀`. -/
theorem hasDerivAt_of_secant_bounds
    (g : ℝ → X) (v : X) (u₀ : ℝ)
    (hpos : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ‖g (u₀ + t) - g u₀ - t • v‖ ≤ ε * t)
    (hneg : ∀ ε > 0, ∃ δ > 0, ∀ t, -δ < t → t < 0 →
      ‖g (u₀ + t) - g u₀ - t • v‖ ≤ ε * (-t)) :
    HasDerivAt g v u₀ := by
  apply hasDerivAt_of_eventually_le_pos_neg g v u₀
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hpos ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hbound t ht.1 ht.2
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hneg ε hε
    have hδneg : -δ < (0 : ℝ) := neg_lt_zero.mpr hδ
    filter_upwards [Ioo_mem_nhdsLT hδneg] with t ht
    exact hbound t ht.1 ht.2

/-- Convergence of a normalized secant model at zero gives the
derivative once the model agrees with the genuine secant at every nonzero increment. -/
theorem hasDerivAt_of_tendsto_normalized_secant
    (g q : ℝ → X) (v : X) (u : ℝ)
    (hq : Tendsto q (𝓝 0) (𝓝 v))
    (hsecant : ∀ t, t ≠ 0 → q t = t⁻¹ • (g (u + t) - g u)) :
    HasDerivAt g v u := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Tendsto.congr' _ (hq.mono_left inf_le_left)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hsecant t ht

/-- Evaluating a BoundedContinuousFunction-valued map at a
fixed point preserves its filter convergence. -/
theorem tendsto_boundedContinuousFunction_apply
    {I α Y : Type*} [TopologicalSpace I] [TopologicalSpace α]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : I → BoundedContinuousFunction α Y)
    (f : BoundedContinuousFunction α Y) (l : Filter I) (x : α)
    (hF : Tendsto F l (𝓝 f)) :
    Tendsto (fun i ↦ F i x) l (𝓝 (f x)) := by
  exact ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto f).comp hF

/-- A convergent BoundedContinuousFunction-valued secant,
after fixed-point evaluation and constant scaling, yields the derivative of the underlying map. -/
theorem hasDerivAt_of_tendsto_boundedContinuousFunction_secant
    {α Y : Type*} [TopologicalSpace α]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : ℝ → Y) (sec : ℝ → BoundedContinuousFunction α Y)
    (a : BoundedContinuousFunction α Y) (scale : ℝ) (x : α) (v : Y) (u : ℝ)
    (hsec : Tendsto sec (𝓝 0) (𝓝 a))
    (hscale : ∀ t, t ≠ 0 →
      scale • sec t x = t⁻¹ • (g (u + t) - g u))
    (hvalue : scale • a x = v) :
    HasDerivAt g v u := by
  have heval : Tendsto (fun t ↦ sec t x) (𝓝 0) (𝓝 (a x)) :=
    tendsto_boundedContinuousFunction_apply sec a (𝓝 0) x hsec
  have hscaled : Tendsto (fun t ↦ scale • sec t x) (𝓝 0)
      (𝓝 (scale • a x)) := by
    exact tendsto_const_nhds.smul heval
  rw [hvalue] at hscaled
  exact hasDerivAt_of_tendsto_normalized_secant g (fun t ↦ scale • sec t x) v u
    hscaled hscale

/-- A pointwise derivative field that is continuous upgrades the
underlying scalar map to a globally first-order continuously differentiable map. -/
theorem contDiff_one_of_hasDerivAt_continuous
    (g v : ℝ → X)
    (hderiv : ∀ u, HasDerivAt g (v u) u)
    (hv : Continuous v) :
    ContDiff ℝ 1 g := by
  rw [contDiff_one_iff_deriv]
  constructor
  · intro u
    exact (hderiv u).differentiableAt
  · have hderiv_eq : deriv g = v := by
      funext u
      exact (hderiv u).deriv
    rw [hderiv_eq]
    exact hv

/-- A bounded continuous secant family with a continuous limit
field yields first-order continuous differentiability when its scaled evaluations are the genuine
nonzero secants at every base point. -/
theorem contDiff_one_of_tendsto_boundedContinuousFunction_secant
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : ℝ → Y) (sec : ℝ → BoundedContinuousFunction ℝ Y)
    (a : BoundedContinuousFunction ℝ Y) (scale : ℝ) (v : ℝ → Y)
    (hsec : Tendsto sec (𝓝 0) (𝓝 a))
    (hscale : ∀ u t, t ≠ 0 →
      scale • sec t u = t⁻¹ • (g (u + t) - g u))
    (hvalue : ∀ u, scale • a u = v u)
    (hv : Continuous v) :
    ContDiff ℝ 1 g := by
  apply contDiff_one_of_hasDerivAt_continuous g v ?_ hv
  intro u
  apply hasDerivAt_of_tendsto_boundedContinuousFunction_secant
    g sec a scale u (v u) u hsec
  · intro t ht
    exact hscale u t ht
  · exact hvalue u

end LocalInvariantGraph

end

section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- At a nonzero step `h`, the extended slope `dslope f x (x + h)` of a scalar-valued
function is the forward difference quotient `(f (x + h) - f x) / h`. -/
theorem dslope_add_eq_div (f : 𝕜 → 𝕜) (x h : 𝕜) (hh : h ≠ 0) :
    dslope f x (x + h) = (f (x + h) - f x) / h := by
  have hne : x + h ≠ x := by
    simpa using hh
  rw [dslope_of_ne f hne, slope_def_field, add_sub_cancel_left]

/-- A function has derivative `f'` at `x` exactly when its extended difference quotients
`dslope f x (x + h)` converge to `f'` along the full neighborhood of zero. At zero step,
the extended quotient is `deriv f x`. -/
theorem hasDerivAt_iff_tendsto_dslope_add {f : 𝕜 → E} {f' : E} {x : 𝕜} :
    HasDerivAt f f' x ↔ Tendsto (fun h ↦ dslope f x (x + h)) (𝓝 0) (𝓝 f') := by
  constructor
  · intro hf
    have hcont : ContinuousAt (dslope f x) x :=
      continuousAt_dslope_same.mpr hf.differentiableAt
    have hadd : ContinuousAt (fun h : 𝕜 ↦ x + h) 0 :=
      continuousAt_const.add continuousAt_id
    have hcont' : ContinuousAt (dslope f x) ((fun h : 𝕜 ↦ x + h) 0) := by
      simpa only [add_zero] using hcont
    have hcomp : ContinuousAt (fun h : 𝕜 ↦ dslope f x (x + h)) 0 := hcont'.comp hadd
    simpa only [add_zero, dslope_same, hf.deriv] using hcomp.tendsto
  · intro hdslope
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    refine Tendsto.congr' ?_ (hdslope.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : x + h ≠ x := by
      simpa using (show h ≠ 0 from hh)
    rw [dslope_of_ne f hne, slope_def_module, add_sub_cancel_left]

/-- If `f` has derivative `f'` at `x`, its extended difference quotients
`dslope f x (x + h)` converge to `f'` as `h` tends to zero. -/
theorem HasDerivAt.tendsto_dslope_add {f : 𝕜 → E} {f' : E} {x : 𝕜} (hf : HasDerivAt f f' x) :
    Tendsto (fun h ↦ dslope f x (x + h)) (𝓝 0) (𝓝 f') :=
  hasDerivAt_iff_tendsto_dslope_add.mp hf

end
