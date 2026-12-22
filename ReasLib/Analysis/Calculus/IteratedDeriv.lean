/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Order.OrderClosed
public import ReasLib.Algebra.Factorial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import ReasLib.Analysis.Calculus.DifferenceQuotient

/-!
# Iterated derivatives, affine-line restrictions, and monomials

Within-iterated derivatives and ordinary iterated derivatives agree at interior points of a
closed interval whenever the function is smooth enough on the whole interval. Along an affine
line, ordinary iterated derivatives are diagonal evaluations of iterated Fréchet derivatives.
Factorial-normalized vector monomials have constant top derivatives and vanishing lower
derivatives at zero. Operator-norm oscillation bounds control radial derivative differences.
-/

open Set SignType

/-- Iterated derivatives of a compactly supported curve have compact support. -/
public theorem LocalInvariantGraph.iteratedDeriv_hasCompactSupport
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero =>
      simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv

/-- If `f : ℝ → ℝ` is `ContDiffOn ℝ (n+1)` on `Set.Icc x0 x` and `x0 < x`, then the `k`-th
iterated derivative of `f` within `Set.Icc x0 x` at an interior point `c ∈ Set.Ioo x0 x` equals
the ordinary `k`-th iterated derivative, for every `k ≤ n+1`. -/
public theorem iteratedDerivWithin_eq_iteratedDeriv_Icc {f : ℝ → ℝ} {x0 x c : ℝ} {k n : ℕ}
    (hx0x : x0 < x) (hc : c ∈ Set.Ioo x0 x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x)) (hk : k ≤ n + 1) :
    iteratedDerivWithin k f (Set.Icc x0 x) c = iteratedDeriv k f c := by
  have hcIcc : c ∈ Set.Icc x0 x := Set.Ioo_subset_Icc_self hc
  have hcontWithin : ContDiffWithinAt ℝ (n + 1) f (Set.Icc x0 x) c :=
    hcont.contDiffWithinAt hcIcc
  have hcontAt : ContDiffAt ℝ (n + 1) f c :=
    (contDiffWithinAt_iff_contDiffAt (Icc_mem_nhds hc.1 hc.2)).1 hcontWithin
  exact
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx0x)
      (hcontAt.of_le (by exact_mod_cast hk)) hcIcc

@[expose] public section

namespace ReasLib

/-- The iterated derivative of a shifted real monomial has a falling-product coefficient. -/
lemma iteratedDeriv_sub_pow
    (n k : ℕ) (a x : ℝ) :
    iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x =
      Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k) := by
  have hComp :=
    congrArg (fun g : ℝ → ℝ => g x)
      (iteratedDeriv_comp_add_const k (fun z : ℝ => z ^ n) (-a))
  have hPow :
      iteratedDeriv k (fun z : ℝ => z ^ n) (x + (-a)) =
        Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x + (-a)) ^ (n - k) := by
    calc
      iteratedDeriv k (fun z : ℝ => z ^ n) (x + (-a))
          = (deriv^[k] (fun z : ℝ => z ^ n)) (x + (-a)) := by
              rw [iteratedDeriv_eq_iterate]
      _ = Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x + (-a)) ^ (n - k) := by
            simp
  calc
    iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x
        = iteratedDeriv k (fun y : ℝ => (y + (-a)) ^ n) x := by
            simp [sub_eq_add_neg]
    _ = iteratedDeriv k (fun z : ℝ => z ^ n) (x + (-a)) := by
          simpa [sub_eq_add_neg] using hComp
    _ = Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x + (-a)) ^ (n - k) := hPow
    _ = Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k) := by
          simp [sub_eq_add_neg]

/-- A constant multiple of a shifted real monomial has the correspondingly scaled iterated derivative. -/
lemma iteratedDeriv_const_mul_sub_pow
    (n k : ℕ) (a c x : ℝ) :
    iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
      c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) := by
  have hContDiff : ContDiff ℝ ⊤ (fun y : ℝ => (y - a) ^ n) := by
    exact (contDiff_id.sub contDiff_const).pow n
  have hContDiffAtK : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y : ℝ => (y - a) ^ n) x := by
    exact hContDiff.contDiffAt.of_le le_top
  have hConstMul :
      iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
        c * iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x :=
    iteratedDeriv_const_mul (x := x) (n := k) (f := fun y : ℝ => (y - a) ^ n) c hContDiffAtK
  calc
    iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x
        = c * iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x := hConstMul
    _ = c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) := by
          rw [iteratedDeriv_sub_pow n k a x]

/-- A scaled shifted real monomial is smooth, with factorial-ratio derivatives through its degree and zero derivatives above its degree. -/
theorem iteratedDeriv_const_mul_sub_pow_spec
    (n : ℕ) (a c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => c * (x - a) ^ n) ∧
      (∀ k : ℕ, k ≤ n →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
            c * ((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k)) ∧
      (∀ k : ℕ, n < k →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x = 0) := by
  constructor
  · exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow n)
  constructor
  · intro k hk x
    calc
      iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x
          = c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) :=
            iteratedDeriv_const_mul_sub_pow n k a c x
      _ = c * (((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k)) := by
            rw [prod_range_sub_natCast_eq_factorial_div n hk]
      _ = c * ((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k) := by
            rw [mul_assoc]
  · intro k hnk x
    calc
      iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x
          = c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) :=
            iteratedDeriv_const_mul_sub_pow n k a c x
      _ = 0 := by
            rw [prod_range_sub_natCast_eq_zero n hnk]
            simp

open Filter
open scoped Topology NNReal

universe u v w

variable {Y : Type u} {X : Type v} {Z : Type w}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Differentiating a function along an affine line applies its Fréchet
derivative to the line direction. -/
lemma deriv_comp_add_smul_of_differentiableAt {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {x h : V} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • h)) :
    deriv (fun s : ℝ ↦ f (x + s • h)) t = fderiv ℝ f (x + t • h) h := by
  -- Apply the Fréchet chain rule to the affine line and identify its derivative with `h`.
  have hline : Differentiable ℝ (fun s : ℝ ↦ x + s • h) := by fun_prop
  convert fderiv_comp_deriv t hf hline.differentiableAt
  · simp only [Function.comp_apply]
  · simpa using (deriv_smul_const (x := t) differentiableAt_id h).symm

/-- The derivative of a diagonal evaluation of an iterated Fréchet derivative
along a line is the next diagonal iterated derivative. -/
lemma deriv_iteratedFDeriv_comp_add_smul {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {x h : V} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f (x + t • h)) :
    deriv (fun s : ℝ ↦ iteratedFDeriv ℝ n f (x + s • h) (fun _ ↦ h)) t =
      iteratedFDeriv ℝ (n + 1) f (x + t • h) (fun _ ↦ h) := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) (x + t • h) := by
    -- One further derivative exists because `f` is `C^(n+1)` at this point.
    apply hf.differentiableAt_iteratedFDeriv
    norm_cast
    exact Nat.lt_succ_self n
  -- First evaluate the multilinear-map-valued derivative on the fixed diagonal.
  convert deriv_comp_add_smul_of_differentiableAt
    (hdiff.continuousMultilinear_apply_const (fun _ ↦ h))
  -- The derivative of the `n`-th iterated derivative is its `(n+1)`-st derivative.
  exact hdiff.iteratedFDeriv_succ_apply_left'

/-- Iterated derivatives of an affine-line restriction are diagonal evaluations
of the corresponding iterated Fréchet derivatives. -/
lemma iteratedDeriv_comp_add_smul {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {x h : V} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f (x + t • h)) :
    iteratedDeriv n (fun s : ℝ ↦ f (x + s • h)) t =
      iteratedFDeriv ℝ n f (x + t • h) (fun _ ↦ h) := by
  induction n generalizing t with
  | zero =>
      -- Both zeroth derivatives are the original function value.
      simp only [iteratedDeriv_zero]
      exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := f) (x := x + t • h) (fun _ ↦ h)
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have heventually :
          iteratedDeriv n (fun s : ℝ ↦ f (x + s • h)) =ᶠ[𝓝 t]
            fun s ↦ iteratedFDeriv ℝ n f (x + s • h) (fun _ ↦ h) := by
        have hline : Continuous (fun s : ℝ ↦ x + s • h) := by fun_prop
        filter_upwards [hline.continuousAt.eventually (hf.eventually (by simp))] with s hs
        exact ih (hs.of_le (by norm_num))
      rw [heventually.deriv_eq]
      exact deriv_iteratedFDeriv_comp_add_smul hf

/-- The top iterated derivative of a factorial-normalized vector monomial is
the constant vector coefficient. -/
lemma iteratedDeriv_factorialInv_pow_smul (m : ℕ) (a : Z) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ ((m.factorial : ℝ)⁻¹ * s ^ m) • a) t = a := by
  -- Differentiate the scalar monomial, then cancel its factorial normalization.
  rw [iteratedDeriv_smul_const (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
    Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]

/-- Every derivative below the degree of a factorial-normalized vector
monomial vanishes at zero. -/
lemma iteratedDeriv_factorialInv_pow_smul_zero {m k : ℕ} (hk : k < m) (a : Z) :
    iteratedDeriv k (fun s : ℝ ↦ ((m.factorial : ℝ)⁻¹ * s ^ m) • a) 0 = 0 := by
  -- The remaining positive power of zero kills each lower derivative.
  rw [iteratedDeriv_smul_const (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  simp only [zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero, zero_smul]

/-- An operator-norm oscillation bound for a joint iterated derivative bounds
the corresponding scalar radial derivative difference. -/
lemma norm_iteratedDeriv_radial_sub_le (m : ℕ) (g : Y × X → Z)
    (y : Y) (x h : X) (t c : ℝ)
    (ht : ContDiffAt ℝ m g (y, x + t • h))
    (hzero : ContDiffAt ℝ m g (y, x))
    (hosc : ‖iteratedFDeriv ℝ m g (y, x + t • h) -
      iteratedFDeriv ℝ m g (y, x)‖ ≤ c) :
    ‖iteratedDeriv m (fun s : ℝ ↦ g (y, x + s • h)) t -
      iteratedDeriv m (fun s : ℝ ↦ g (y, x + s • h)) 0‖ ≤
        c * ‖h‖ ^ m := by
  have ht' : ContDiffAt ℝ m g ((y, x) + t • ((0, h) : Y × X)) := by
    simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using ht
  have hzero' : ContDiffAt ℝ m g ((y, x) + (0 : ℝ) • ((0, h) : Y × X)) := by
    simpa only [zero_smul, add_zero] using hzero
  have htderiv := iteratedDeriv_comp_add_smul
    (f := g) (x := (y, x)) (h := ((0, h) : Y × X)) (t := t) ht'
  have hzeroderiv := iteratedDeriv_comp_add_smul
    (f := g) (x := (y, x)) (h := ((0, h) : Y × X)) (t := 0) hzero'
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_smul] at htderiv hzeroderiv
  rw [htderiv, hzeroderiv]
  calc
    ‖iteratedFDeriv ℝ m g (y, x + t • h) (fun _ ↦ (0, h)) -
        iteratedFDeriv ℝ m g (y, x) (fun _ ↦ (0, h))‖ =
        ‖(iteratedFDeriv ℝ m g (y, x + t • h) -
          iteratedFDeriv ℝ m g (y, x)) (fun _ ↦ (0, h))‖ := by
            rw [sub_apply]
    _ ≤ ‖iteratedFDeriv ℝ m g (y, x + t • h) -
          iteratedFDeriv ℝ m g (y, x)‖ * ∏ _i : Fin m, ‖((0, h) : Y × X)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ c * ∏ _i : Fin m, ‖((0, h) : Y × X)‖ :=
      mul_le_mul_of_nonneg_right hosc (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = c * ‖h‖ ^ m := by
      simp only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg h), Finset.prod_const,
        Finset.card_fin]

/-- For a globally `C^(m+1)` function and `r ≤ m`, a bound `B` on the next iterated derivative
on a closed interval makes the `r`-th iterated derivative Lipschitz there with constant `B`. -/
theorem iteratedDerivBoundLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {m r : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (hr : r ≤ m) (a b : ℝ) (B : ℝ≥0)
    (hbound : ∀ x ∈ Icc a b, ‖iteratedDeriv (r + 1) f x‖ ≤ B) :
    LipschitzOnWith B (iteratedDeriv r f) (Icc a b) := by
  have horder : (r : WithTop ℕ∞) < (m + 1 : ℕ) := by
    exact_mod_cast Nat.lt_succ_of_le hr
  have hd := hf.differentiable_iteratedDeriv r horder
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ ↦ hd x)
  · intro x hx
    rw [← iteratedDeriv_succ]
    exact_mod_cast hbound x hx
  · exact convex_Icc a b

end ReasLib

noncomputable section

open scoped NNReal Topology
open Filter Set

namespace LocalInvariantGraph

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Curry packaging of a scalar top-jet derivative.

Given a scalar derivative `HasDerivAt (iteratedDeriv m ζ) v u` of the top jet, we package it into
the multilinear holonomic obligation

  `HasFDerivAt (fun y ↦ (ftaylorSeries ℝ ζ y) m) A u`

where `A : ℝ →L[ℝ] (ℝ [×m]→L[ℝ] X)` is the `curryLeft` of a continuous multilinear section value.
The construction applies to every order `m`, including zero. -/

/-- The multilinear section value at order `m` determined by a scalar derivative value `v : X`.
It is the `uncurryLeft` of the linear map `t ↦ t • (piFieldEquiv v)`, so its `curryLeft` recovers
exactly that map. -/
noncomputable def topSectionValue (m : ℕ) (v : X) : (ℝ [×(m + 1)]→L[ℝ] X) :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X) v)).uncurryLeft

/-- Continuity of the section `u ↦ topSectionValue m (v u)` reduces to continuity of `v`.
The map factors as `v ↦ piFieldEquiv v ↦ smulRight 1 (·) ↦ ·.uncurryLeft`, each stage a continuous
(linear) construction. -/
theorem continuous_topSectionValue (m : ℕ) (v : ℝ → X) (hv : Continuous v) :
    Continuous (fun u ↦ topSectionValue m (v u)) := by
  -- Stage 1: `x ↦ piFieldEquiv x` is continuous (a linear isometry equiv).
  have h1 : Continuous (fun x : X ↦ (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X) x) :=
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X).continuous
  -- Stage 2: `w ↦ smulRight (1) w = smulRightL ℝ ℝ _ 1 w` is a continuous linear map.
  have h2 : Continuous (fun w : (ℝ [×m]→L[ℝ] X) ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) := by
    have hcont := (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ [×m]→L[ℝ] X)
      (1 : ℝ →L[ℝ] ℝ)).continuous
    refine hcont.congr ?_
    intro w
    simp [ContinuousLinearMap.smulRightL_apply_apply]
  -- Stage 3: the inverse leg of the curry isometry equiv is continuous.  Compose it (kept in the
  -- equiv's own type language, not restated as a `fun g ↦ uncurryLeft g`, which fails to infer the
  -- multilinear family) with stages 1–2, then identify with `topSectionValue` (defeq via
  -- `(equiv).symm w = w.uncurryLeft`).
  have hsymm := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ) X).symm.continuous
  have hcomp := hsymm.comp ((h2.comp h1).comp hv)
  refine hcomp.congr ?_
  intro u
  rfl

/-- The `curryLeft` of `topSectionValue m v` is the linear map `t ↦ t • (piFieldEquiv v)`. -/
theorem topSectionValue_curryLeft (m : ℕ) (v : X) :
    (topSectionValue m v).curryLeft =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X) v) := by
  dsimp only [topSectionValue]
  exact ContinuousLinearMap.curry_uncurryLeft _

/-- Left currying of the multilinear section value of `v` gives scalar multiplication
by `v` followed by the multilinear embedding. -/
theorem topSectionValue_curryLeft_eq_comp (m : ℕ) (v : X) :
    (topSectionValue m v).curryLeft =
      ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X).toContinuousLinearEquiv :
          X →L[ℝ] (ℝ [×m]→L[ℝ] X)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  rw [topSectionValue_curryLeft]
  apply ContinuousLinearMap.ext
  intro t
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_smul]

/-- A scalar derivative of the top jet upgrades to the multilinear holonomic
obligation.  `A u := (topSectionValue m (v u)).curryLeft` is the required Fréchet derivative of
`y ↦ iteratedFDeriv ℝ m ζ y` at `u`. -/
theorem hasFDerivAt_iteratedFDeriv_of_hasDerivAt
    (m : ℕ) (ζ : ℝ → X) (v : ℝ → X) (u : ℝ)
    (hderiv : HasDerivAt (iteratedDeriv m ζ) (v u) u) :
    HasFDerivAt (fun y ↦ (ftaylorSeries ℝ ζ y) m)
      (topSectionValue m (v u)).curryLeft u := by
  -- Both `ftaylorSeries ℝ ζ` and `piFieldEquiv ∘ iteratedDeriv m ζ` represent the
  -- `m`-th iterated Fréchet derivative.
  have hcomp_eq : (fun y ↦ (ftaylorSeries ℝ (ζ : ℝ → X) y) m) =
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X) ∘ (iteratedDeriv m ζ) := by
    funext y
    -- `ftaylorSeries ℝ ζ y m = iteratedFDeriv ℝ m ζ y` definitionally.
    change iteratedFDeriv ℝ m ζ y = _
    rw [iteratedFDeriv_eq_equiv_comp]
  rw [hcomp_eq]
  -- The linear isometry equiv composes with the scalar `HasFDerivAt`.
  have hlin : HasFDerivAt
      (fun w : X ↦ (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X) w)
      ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X).toContinuousLinearEquiv
        : X →L[ℝ] (ℝ [×m]→L[ℝ] X))
      (iteratedDeriv m ζ u) :=
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) X).toContinuousLinearEquiv.hasFDerivAt
  have hfd_scalar : HasFDerivAt (iteratedDeriv m ζ)
      (ContinuousLinearMap.toSpanSingleton ℝ (v u)) u :=
    hderiv.hasFDerivAt
  have hcomp := hlin.comp u hfd_scalar
  -- Identify the composed derivative with `(topSectionValue m (v u)).curryLeft`.
  rw [topSectionValue_curryLeft_eq_comp]
  exact hcomp

/-- Explicit two-sided secant bounds on the scalar
`m`-th iterated derivative produce the curried Fréchet derivative required by a holonomic
top section. -/
theorem hasFDerivAt_iteratedFDeriv_of_secant_bounds
    (m : ℕ) (ζ : ℝ → X) (v : ℝ → X) (u : ℝ)
    (hpos : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ‖iteratedDeriv m ζ (u + t) - iteratedDeriv m ζ u - t • v u‖ ≤ ε * t)
    (hneg : ∀ ε > 0, ∃ δ > 0, ∀ t, -δ < t → t < 0 →
      ‖iteratedDeriv m ζ (u + t) - iteratedDeriv m ζ u - t • v u‖ ≤ ε * (-t)) :
    HasFDerivAt (fun y ↦ (ftaylorSeries ℝ ζ y) m)
      (topSectionValue m (v u)).curryLeft u := by
  have hderiv : HasDerivAt (iteratedDeriv m ζ) (v u) u :=
    hasDerivAt_of_secant_bounds (iteratedDeriv m ζ) (v u) u hpos hneg
  exact hasFDerivAt_iteratedFDeriv_of_hasDerivAt m ζ v u hderiv

end LocalInvariantGraph

end
