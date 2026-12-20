/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Analysis.Calculus.LineDeriv.Iterated
public import Mathlib.Data.Set.Restrict
import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Reciprocal Hessian local norms along lines

Along the line t ↦ x + t • h, the associated univariate function is
the reciprocal of the Hessian local norm of h. Its parameter domain
requires the line point to lie in the original domain and the Hessian
quadratic form in direction h to be strictly positive there.

For a three times continuously differentiable function on an open
domain, the derivative of this slice is the negative third directional
derivative divided by twice the cube of the local norm. A bound on
the absolute value of this ratio gives a bound on the derivative
within the parameter domain.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 5.
-/

public section

open scoped Gradient Topology ContDiff

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The parameter domain of the reciprocal Hessian local-norm slice consists of the parameters
`t` for which `x + t • h` lies in `dom` and the Hessian local norm of `h` there is positive. -/
@[expose] def associatedUnivariateFunctionDomain (dom : Set E) (f : E → ℝ)
    (x h : E) : Set ℝ :=
  {t | x + t • h ∈ dom ∧ 0 < ConvexAnalysis.hessianLocalNorm f (x + t • h) h}

/-- Membership in the parameter domain means that the shifted point `x + t • h` lies in `dom`
and the Hessian local norm of `h` there is strictly positive. -/
theorem mem_associatedUnivariateFunctionDomain_iff
    (dom : Set E) (f : E → ℝ) (x h : E) (t : ℝ) :
    t ∈ associatedUnivariateFunctionDomain dom f x h ↔
      x + t • h ∈ dom ∧ 0 < ConvexAnalysis.hessianLocalNorm f (x + t • h) h :=
  Iff.rfl

/-- A parameter belongs to the domain precisely when the shifted point lies in `dom` and
the Hessian quadratic form of `f` there is strictly positive in the direction `h`. -/
theorem mem_associatedUnivariateFunctionDomain_iff_hessian
    (dom : Set E) (f : E → ℝ) (x h : E) (t : ℝ) :
    t ∈ associatedUnivariateFunctionDomain dom f x h ↔
      x + t • h ∈ dom ∧ 0 < inner ℝ h ((fderiv ℝ (∇ f) (x + t • h)) h) := by
  simp only [mem_associatedUnivariateFunctionDomain_iff, ConvexAnalysis.hessianLocalNorm_def,
    hessian_def, Real.sqrt_pos]

/-- The reciprocal of the square root of the Hessian quadratic form of `f` in direction `h`
along the line `t ↦ x + t • h`, restricted to parameters where the shifted point lies in `dom`
and the quadratic form is positive. -/
@[expose] def associatedUnivariateFunction (dom : Set E) (f : E → ℝ) (x h : E) :
    associatedUnivariateFunctionDomain dom f x h → ℝ :=
  (associatedUnivariateFunctionDomain dom f x h).domRestrict
    (directionalSlice (fun y ↦ 1 / ConvexAnalysis.hessianLocalNorm f y h) x h)

/-- Evaluating the restricted slice gives the reciprocal of the Hessian local norm of `h`
at `x + t • h`. -/
@[simp] theorem associatedUnivariateFunction_apply
    (dom : Set E) (f : E → ℝ) (x h : E)
    (t : associatedUnivariateFunctionDomain dom f x h) :
    associatedUnivariateFunction dom f x h t =
      1 / ConvexAnalysis.hessianLocalNorm f (x + (t : ℝ) • h) h :=
  rfl

/-- Evaluating the restricted slice gives the reciprocal of the square root of the Hessian
quadratic form of `f` in direction `h` at `x + t • h`. -/
theorem associatedUnivariateFunction_apply_eq_inv_sqrt_hessian
    (dom : Set E) (f : E → ℝ) (x h : E)
    (t : associatedUnivariateFunctionDomain dom f x h) :
    associatedUnivariateFunction dom f x h t =
      1 / Real.sqrt (inner ℝ h ((fderiv ℝ (∇ f) (x + (t : ℝ) • h)) h)) := by
  simp only [associatedUnivariateFunction_apply, ConvexAnalysis.hessianLocalNorm_def, hessian_def]

/-- If `x ∈ dom` and the Hessian quadratic form of `f` at `x` is positive along `h`, then `0`
belongs to the parameter domain of the reciprocal Hessian local-norm slice. -/
theorem zero_mem_associatedUnivariateFunctionDomain
    {dom : Set E} {f : E → ℝ} {x h : E}
    (hx : x ∈ dom)
    (hh : 0 < inner ℝ h ((fderiv ℝ (∇ f) x) h)) :
    (0 : ℝ) ∈ associatedUnivariateFunctionDomain dom f x h := by
  exact (mem_associatedUnivariateFunctionDomain_iff_hessian dom f x h 0).2
    ⟨by simpa only [zero_smul, add_zero] using hx,
     by simpa only [zero_smul, add_zero] using hh⟩

variable {dom : Set E} {f : E → ℝ} {x h : E}

omit [CompleteSpace E] in
/-- The affine-line restriction is C³ at a parameter whose shifted point lies in
the open C³ domain of the function. -/
private theorem directionalSlice_contDiffAt_three
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    {t : ℝ} (ht : x + t • h ∈ dom) :
    ContDiffAt ℝ 3 (directionalSlice f x h) t := by
  -- Restrict the ambient `C³` function to the affine line through `x` in direction `h`.
  have hft : ContDiffAt ℝ 3 f (x + t • h) := hcont.contDiffAt (hdom_open.mem_nhds ht)
  have hline : ContDiffAt ℝ 3 (fun s : ℝ ↦ x + s • h) t := by
    simpa using (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const) :
      ContDiffAt ℝ 3 (fun s : ℝ ↦ x + s • h) t)
  rw [show directionalSlice f x h = (fun s : ℝ ↦ f (x + s • h)) from
    funext (directionalSlice_apply f x h)]
  simpa only [Function.comp_def] using hft.comp t hline

/-- At a parameter whose shifted point lies in the open C³ domain, the second
iterated derivative along the line equals the Hessian quadratic form at that point. -/
private theorem directionalSlice_iteratedDeriv_two_eq_hessian_quadratic_form
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    {s : ℝ} (hs : x + s • h ∈ dom) :
    iteratedDeriv 2 (directionalSlice f x h) s =
      inner ℝ h ((fderiv ℝ (∇ f) (x + s • h)) h) := by
  have hshift :
      (fun z : ℝ ↦ directionalSlice f x h (s + z)) =
        directionalSlice f (x + s • h) h := by
    -- Translate the parameter so that the shifted slice is again a directional slice at `0`.
    funext z
    simp [directionalSlice, add_smul, add_assoc]
  calc
    iteratedDeriv 2 (directionalSlice f x h) s
      = iteratedDeriv 2 (fun z : ℝ ↦ directionalSlice f x h (s + z)) 0 := by
          simpa using congrArg (fun k : ℝ → ℝ ↦ k 0)
            (iteratedDeriv_comp_const_add 2 (directionalSlice f x h) s).symm
    _ = secondDirectionalDerivative f (x + s • h) h := by
          rw [hshift, secondDirectionalDerivative]
    _ = inner ℝ h (hessian f (x + s • h) h) := by
          exact secondDirectionalDerivative_eq_hessian_quadratic_form_of_mem hdom_open hcont hs
    _ = inner ℝ h ((fderiv ℝ (∇ f) (x + s • h)) h) := by
          rw [hessian_def]

omit [CompleteSpace E] in
/-- The third iterated derivative along the affine line at a parameter equals
the third directional derivative at the shifted base point. -/
private theorem directionalSlice_iteratedDeriv_three_eq_thirdDirectionalDerivative
    (s : ℝ) :
    iteratedDeriv 3 (directionalSlice f x h) s =
      thirdDirectionalDerivative f (x + s • h) h := by
  have hshift :
      (fun z : ℝ ↦ directionalSlice f x h (s + z)) =
        directionalSlice f (x + s • h) h := by
    -- The same translation identity works at third order.
    funext z
    simp [directionalSlice, add_smul, add_assoc]
  calc
    iteratedDeriv 3 (directionalSlice f x h) s
      = iteratedDeriv 3 (fun z : ℝ ↦ directionalSlice f x h (s + z)) 0 := by
          simpa using congrArg (fun k : ℝ → ℝ ↦ k 0)
            (iteratedDeriv_comp_const_add 3 (directionalSlice f x h) s).symm
    _ = thirdDirectionalDerivative f (x + s • h) h := by
          rw [hshift, thirdDirectionalDerivative]

/-- The natural slice domain is a neighborhood of each of its points. Both the
ambient domain condition and positivity of the Hessian local norm persist along the line. -/
private theorem associatedUnivariateFunctionDomain_mem_nhds
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    {t : ℝ} (ht : t ∈ associatedUnivariateFunctionDomain dom f x h) :
    associatedUnivariateFunctionDomain dom f x h ∈ 𝓝 t := by
  rcases (mem_associatedUnivariateFunctionDomain_iff dom f x h t).1 ht with ⟨ht_dom, ht_pos⟩
  let q : ℝ → ℝ := fun s ↦ iteratedDeriv 2 (directionalSlice f x h) s
  have hslice3 : ContDiffAt ℝ 3 (directionalSlice f x h) t :=
    directionalSlice_contDiffAt_three hdom_open hcont ht_dom
  have hq_diff : DifferentiableAt ℝ q t := by
    -- A `C³` slice has a differentiable second iterated derivative.
    have hdiffWithin :
        DifferentiableWithinAt ℝ
          (iteratedDerivWithin 2 (directionalSlice f x h) Set.univ)
          Set.univ
          t := by
      exact
        hslice3.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
          (by norm_num : (2 : ℕ∞ω) < (3 : ℕ∞ω))
          (by simp)
    simpa [q, iteratedDerivWithin_univ, differentiableWithinAt_univ] using hdiffWithin
  have hq_pos : 0 < q t := by
    -- Positivity of the local norm is exactly positivity of the shifted slice Hessian quadratic
    -- form.
    have hsqrt_pos : 0 < Real.sqrt (q t) := by
      simpa [q, ConvexAnalysis.hessianLocalNorm_def, hessian_def,
        directionalSlice_iteratedDeriv_two_eq_hessian_quadratic_form hdom_open hcont ht_dom] using
        ht_pos
    exact Real.sqrt_pos.mp hsqrt_pos
  have hline_mem : {s : ℝ | x + s • h ∈ dom} ∈ 𝓝 t := by
    -- Openness of `dom` pulls back to a neighborhood along the affine line.
    have hline_cont : ContinuousAt (fun s : ℝ ↦ x + s • h) t := by
      exact
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const) :
          ContinuousAt (fun s : ℝ ↦ x + s • h) t)
    exact hline_cont.preimage_mem_nhds (hdom_open.mem_nhds ht_dom)
  have hq_mem : {s : ℝ | 0 < q s} ∈ 𝓝 t := by
    -- Continuity of the second slice derivative preserves its positivity near `t`.
    exact hq_diff.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hq_pos)
  refine Filter.mem_of_superset (Filter.inter_mem hline_mem hq_mem) ?_
  intro s hs
  rcases hs with ⟨hs_dom, hs_q⟩
  refine (mem_associatedUnivariateFunctionDomain_iff dom f x h s).2 ?_
  refine ⟨hs_dom, ?_⟩
  -- Convert the positivity of the quadratic form back to positivity of the local norm.
  have hsqrt_pos : 0 < Real.sqrt (q s) := Real.sqrt_pos.mpr hs_q
  simpa [q, ConvexAnalysis.hessianLocalNorm_def, hessian_def,
    directionalSlice_iteratedDeriv_two_eq_hessian_quadratic_form hdom_open hcont hs_dom] using
    hsqrt_pos

/-- If `f` is C³ on the open set `dom`, the ambient slice
`t ↦ 1 / ConvexAnalysis.hessianLocalNorm f (x + t • h) h` has within-derivative equal to
the negative third directional derivative divided by twice the cube of the local norm
at each parameter in `associatedUnivariateFunctionDomain dom f x h`.
Restricting the ambient slice to this domain gives `associatedUnivariateFunction dom f x h`. -/
theorem associatedUnivariateFunction_hasDerivWithinAt
    {t : ℝ}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (ht : t ∈ associatedUnivariateFunctionDomain dom f x h) :
    HasDerivWithinAt
      (directionalSlice (fun y ↦ 1 / ConvexAnalysis.hessianLocalNorm f y h) x h)
      (-(thirdDirectionalDerivative f (x + t • h) h /
          (2 * ConvexAnalysis.hessianLocalNorm f (x + t • h) h ^ (3 : ℕ))))
      (associatedUnivariateFunctionDomain dom f x h)
      t := by
  rcases (mem_associatedUnivariateFunctionDomain_iff dom f x h t).1 ht with ⟨ht_dom, ht_pos⟩
  let q : ℝ → ℝ := fun s ↦ iteratedDeriv 2 (directionalSlice f x h) s
  have hslice3 : ContDiffAt ℝ 3 (directionalSlice f x h) t :=
    directionalSlice_contDiffAt_three hdom_open hcont ht_dom
  have hq_diff : DifferentiableAt ℝ q t := by
    -- A `C³` slice has a differentiable second iterated derivative at the chosen parameter.
    have hdiffWithin :
        DifferentiableWithinAt ℝ
          (iteratedDerivWithin 2 (directionalSlice f x h) Set.univ)
          Set.univ
          t := by
      exact
        hslice3.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
          (by norm_num : (2 : ℕ∞ω) < (3 : ℕ∞ω))
          (by simp)
    simpa [q, iteratedDerivWithin_univ, differentiableWithinAt_univ] using hdiffWithin
  have hq_hasDerivAt :
      HasDerivAt q (thirdDirectionalDerivative f (x + t • h) h) t := by
    -- The derivative of the second iterated derivative is the third iterated derivative.
    have hderiv_q :
        deriv q t = thirdDirectionalDerivative f (x + t • h) h := by
      simpa [q, iteratedDeriv_succ] using
        directionalSlice_iteratedDeriv_three_eq_thirdDirectionalDerivative (f := f) (x := x)
          (h := h) t
    exact hq_diff.hasDerivAt.congr_deriv hderiv_q
  have hq_pos : 0 < q t := by
    have hsqrt_pos : 0 < Real.sqrt (q t) := by
      simpa [q, ConvexAnalysis.hessianLocalNorm_def, hessian_def,
        directionalSlice_iteratedDeriv_two_eq_hessian_quadratic_form hdom_open hcont ht_dom] using
        ht_pos
    exact Real.sqrt_pos.mp hsqrt_pos
  have hq_ne : q t ≠ 0 := ne_of_gt hq_pos
  have hsqrt_ne : Real.sqrt (q t) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hq_within :
      HasDerivWithinAt q (thirdDirectionalDerivative f (x + t • h) h)
        (associatedUnivariateFunctionDomain dom f x h) t :=
    hq_hasDerivAt.hasDerivWithinAt
  have hsqrt_within :
      HasDerivWithinAt
        (fun s : ℝ ↦ Real.sqrt (q s))
        (thirdDirectionalDerivative f (x + t • h) h / (2 * Real.sqrt (q t)))
        (associatedUnivariateFunctionDomain dom f x h)
        t := by
    -- Differentiate the square root of the Hessian quadratic form along the slice.
    exact hq_within.sqrt hq_ne
  have hinv_within :
      HasDerivWithinAt
        (fun s : ℝ ↦ (Real.sqrt (q s))⁻¹)
        (-(thirdDirectionalDerivative f (x + t • h) h / (2 * Real.sqrt (q t))) /
          (Real.sqrt (q t)) ^ (2 : ℕ))
        (associatedUnivariateFunctionDomain dom f x h)
        t := by
    -- Then differentiate the reciprocal to obtain the reciprocal local norm derivative.
    exact hsqrt_within.inv hsqrt_ne
  have hfun :
      directionalSlice (fun y ↦ 1 / ConvexAnalysis.hessianLocalNorm f y h) x h
        =ᶠ[𝓝[associatedUnivariateFunctionDomain dom f x h] t]
        fun s : ℝ ↦ (Real.sqrt (q s))⁻¹ := by
    -- On the slice domain, the ambient representative is exactly the reciprocal square root of
    -- the shifted Hessian quadratic form.
    filter_upwards [self_mem_nhdsWithin] with s hs
    rcases (mem_associatedUnivariateFunctionDomain_iff dom f x h s).1 hs with ⟨hs_dom, _⟩
    simp [q, directionalSlice, one_div, ConvexAnalysis.hessianLocalNorm_def, hessian_def,
      directionalSlice_iteratedDeriv_two_eq_hessian_quadratic_form hdom_open hcont hs_dom]
  have hrewritten :
      HasDerivWithinAt
        (directionalSlice (fun y ↦ 1 / ConvexAnalysis.hessianLocalNorm f y h) x h)
        (-(thirdDirectionalDerivative f (x + t • h) h / (2 * Real.sqrt (q t))) /
          (Real.sqrt (q t)) ^ (2 : ℕ))
        (associatedUnivariateFunctionDomain dom f x h)
        t := by
    exact hinv_within.congr_of_eventuallyEq_of_mem hfun ht
  have hnorm_ne : ConvexAnalysis.hessianLocalNorm f (x + t • h) h ≠ 0 := ne_of_gt ht_pos
  -- Express the derivative coefficient using the Hessian local norm.
  have hcoeff :
      (-(thirdDirectionalDerivative f (x + t • h) h / (2 * Real.sqrt (q t))) /
          (Real.sqrt (q t)) ^ (2 : ℕ)) =
        (-(thirdDirectionalDerivative f (x + t • h) h /
            (2 * ConvexAnalysis.hessianLocalNorm f (x + t • h) h ^ (3 : ℕ)))) := by
    have hsqrt_eq : Real.sqrt (q t) = ConvexAnalysis.hessianLocalNorm f (x + t • h) h := by
      calc
        Real.sqrt (q t)
          = Real.sqrt (inner ℝ h ((fderiv ℝ (∇ f) (x + t • h)) h)) := by
              congr 1
              exact
                directionalSlice_iteratedDeriv_two_eq_hessian_quadratic_form
                  (f := f) (x := x) (h := h) hdom_open hcont ht_dom
        _ = ConvexAnalysis.hessianLocalNorm f (x + t • h) h := by
              rw [ConvexAnalysis.hessianLocalNorm_def, hessian_def]
    rw [hsqrt_eq]
    field_simp [hnorm_ne]
  exact hrewritten.congr_deriv hcoeff

/-- If `f` is C³ on the open set `dom` and the absolute third directional derivative
divided by twice the cube of the Hessian local norm is at most `Mf` throughout the
natural positivity domain, the within-derivative of the ambient reciprocal local-norm
slice has absolute value at most `Mf` at each parameter in that domain. -/
theorem abs_derivWithin_associatedUnivariateFunction_le
    {Mf : NNReal} {t : ℝ}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (ht : t ∈ associatedUnivariateFunctionDomain dom f x h)
    (hbound :
      ∀ {s : ℝ}, s ∈ associatedUnivariateFunctionDomain dom f x h →
        |thirdDirectionalDerivative f (x + s • h) h| /
            (2 * ConvexAnalysis.hessianLocalNorm f (x + s • h) h ^ (3 : ℕ)) ≤ (Mf : ℝ)) :
    |derivWithin
        (directionalSlice (fun y ↦ 1 / ConvexAnalysis.hessianLocalNorm f y h) x h)
        (associatedUnivariateFunctionDomain dom f x h)
        t| ≤ (Mf : ℝ) := by
  -- Differentiate the reciprocal local-norm slice using the explicit bridge formula.
  have hderiv := associatedUnivariateFunction_hasDerivWithinAt hdom_open hcont ht
  have hunique : UniqueDiffWithinAt ℝ (associatedUnivariateFunctionDomain dom f x h) t := by
    -- The natural slice domain is a neighborhood of `t`, so it has unique derivatives there.
    exact uniqueDiffWithinAt_of_mem_nhds
      (associatedUnivariateFunctionDomain_mem_nhds hdom_open hcont ht)
  rw [hderiv.derivWithin hunique]
  -- The hypothesis `hbound` is exactly the absolute-value estimate for the explicit derivative.
  have ht_pos : 0 < ConvexAnalysis.hessianLocalNorm f (x + t • h) h :=
    (mem_associatedUnivariateFunctionDomain_iff dom f x h t).1 ht |>.2
  have htwo_abs : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  have hnorm_abs : |ConvexAnalysis.hessianLocalNorm f (x + t • h) h| =
      ConvexAnalysis.hessianLocalNorm f (x + t • h) h := abs_of_pos ht_pos
  simpa [abs_neg, abs_div, abs_mul, htwo_abs, hnorm_abs] using hbound ht

end
