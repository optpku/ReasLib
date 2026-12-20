/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
import ReasLib.Data.EReal.Infimum
public import ReasLib.Data.EReal.Supremum
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.RightScalarMultiple
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Data.EReal.RealBounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Infimal convolution

The infimal convolution of two extended-real functions takes the infimum of
the sum of their values over decompositions of the argument into two summands.
The finite-family version uses one summand per index. The empty family gives
the extended indicator of zero. Exactness records attainment of the infimum,
and partial infimal convolution holds the first coordinate fixed.

The module proves convexity under hypotheses controlling the value `⊥` and
shows that the effective domain of the binary convolution of two functions
avoiding `⊥` is the Minkowski sum of their effective domains. It also gives
formulas for convolution with indicators, positive scaling, and the
unit-scale slice of the sum of two scaled epigraphs.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 12.
* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 5 and 20.
-/

@[expose] public section

universe u

open scoped Pointwise

section

variable {E : Type u} [AddGroup E]

/-- The infimal convolution of two extended-real-valued functions is the pointwise infimum
of the translates `u ↦ h1 u + h2 (x - u)`. -/
public noncomputable def infimal_convolution (h1 h2 : E → EReal) : E → EReal :=
  fun x ↦ ⨅ u : E, h1 u + h2 (x - u)

infixl:70 " □ " => fun f g x ↦
  infimal_convolution (fun y ↦ (f y : EReal)) (fun y ↦ (g y : EReal)) x

/-- Evaluating the infimal convolution at `x` gives the infimum of `h1 u + h2 (x - u)` over
all `u : E`. -/
public lemma infimal_convolution_apply (h1 h2 : E → EReal) (x : E) :
    (h1 □ h2) x = ⨅ u : E, h1 u + h2 (x - u) := rfl

/-- At a point where the infimal convolution is `⊤`, the decomposition with second
summand zero attains the infimum. -/
theorem infimal_convolution.exists_minimizer_of_eq_top
    {f g : E → EReal} {x : E} (htop : infimal_convolution f g x = ⊤) :
    ∃ y : E, infimal_convolution f g x = f (x - y) + g y := by
  have hle : infimal_convolution f g x ≤ f x + g 0 := by
    change (⨅ u : E, f u + g (x - u)) ≤ f x + g 0
    simpa only [sub_self] using (iInf_le (fun u => f u + g (x - u)) x)
  rw [htop] at hle
  refine ⟨0, ?_⟩
  rw [sub_zero, htop]
  exact (top_unique hle).symm

namespace ERealFunction.infimalConvolution

/-- For functions taking values strictly above `⊥`, infimal convolution is exact at `x`
if some `y` attains the defining infimum of `(f □ g) x`. -/
def ExactAt (f g : E → Set.Ioi (⊥ : EReal)) (x : E) : Prop :=
  ∃ y : E, (f □ g) x = (f y : EReal) + (g (x - y) : EReal)

/-- For functions taking values strictly above `⊥`, infimal convolution is exact
if its defining infimum is attained at every point of its effective domain. -/
def Exact (f g : E → Set.Ioi (⊥ : EReal)) : Prop :=
  ∀ ⦃x : E⦄, x ∈ effective_domain (f □ g) → ExactAt f g x

end ERealFunction.infimalConvolution

end

section

variable {E : Type u} [AddCommGroup E]

section

/-- Positive finite scaling distributes over the infimal convolution of two
extended-real-valued functions on an additive commutative group. -/
lemma smul_infimal_convolution_eq_infimal_convolution_smul
    (h1 h2 : E → EReal) (lam : PosReal) :
    (lam : EReal) • (h1 □ h2) = ((lam : EReal) • h1) □ ((lam : EReal) • h2) := by
  ext x
  have hlam_nonneg : 0 ≤ (lam : EReal) := by
    exact_mod_cast le_of_lt (PosReal.coe_pos lam)
  have hlam_ne_top : (lam : EReal) ≠ ⊤ := EReal.coe_ne_top (lam : ℝ)
  -- Move the scalar through the defining infimum of the infimal convolution.
  calc
    (lam : EReal) * ((h1 □ h2) x)
        = (lam : EReal) * (⨅ u : E, h1 u + h2 (x - u)) := by
            rw [infimal_convolution_apply]
    _ = ⨅ u : E, (lam : EReal) * (h1 u + h2 (x - u)) :=
          smul_iInf_eq_iInf_smul_of_posreal (g := fun u : E ↦ h1 u + h2 (x - u)) lam
    _ = ⨅ u : E, ((lam : EReal) • h1) u + ((lam : EReal) • h2) (x - u) := by
          -- Distribute the positive scalar across the translated objective.
          refine iInf_congr fun u ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
            EReal.left_distrib_of_nonneg_of_ne_top hlam_nonneg hlam_ne_top]
    _ = (((lam : EReal) • h1) □ ((lam : EReal) • h2)) x := by
          rw [infimal_convolution_apply]

end

variable [Module ℝ E]

/-- The infimal convolution of two convex extended-real functions is convex if neither
function takes the value `⊥`. -/
theorem infimal_convolution.isConvex_of_ne_bot
    (f ω : E → EReal) (hf_convex : is_convex_function f) (hω_convex : is_convex_function ω)
    (hf_ne_bot : ∀ x, f x ≠ ⊥) (hω_ne_bot : ∀ x, ω x ≠ ⊥) :
    is_convex_function (f □ ω) := by
  -- Build the jointly convex slice kernel and then minimize in the second coordinate.
  have hSecond : is_convex_function (fun p : E × E ↦ f p.2) := by
    simpa using
      is_convex_function_precompose_linearMap_add
        hf_convex
        (LinearMap.snd ℝ E E)
        (0 : E)
  have hDifference : is_convex_function (fun p : E × E ↦ ω (p.1 - p.2)) := by
    simpa using
      is_convex_function_precompose_linearMap_add
        hω_convex
        (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
        (0 : E)
  have hKernel : is_convex_function (fun p : E × E ↦ f p.2 + ω (p.1 - p.2)) := by
    simpa [Pi.add_apply] using
      is_convex_function_pointwise_add hSecond hDifference
        (fun p ↦ hf_ne_bot p.2)
        (fun p ↦ hω_ne_bot (p.1 - p.2))
  simpa [infimal_convolution_apply] using
    partial_iInf_is_convex_function
      (f := fun p : E × E ↦ f p.2 + ω (p.1 - p.2))
      hKernel

/-- The joint kernel `(x, y) ↦ h₁ y + h₂.toEReal (x - y)` is convex when both
factors are convex and `h₁` never attains `⊥`. -/
lemma infimalConvolutionKernelConvex (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂)
    (h₁_ne_bot : ∀ x, h₁ x ≠ ⊥) :
    is_convex_function (fun p : E × E ↦ h₁ p.2 + (Real.toEReal ∘ h₂) (p.1 - p.2)) := by
  -- Lift the real-valued factor to an extended-real convex function.
  have hh₂_convex : is_convex_function (Real.toEReal ∘ h₂) := Function.toEReal_isConvexFunction hh₂
  -- View `p ↦ h₁ p.2` as precomposition with the second projection.
  have hSecond : is_convex_function (fun p : E × E ↦ h₁ p.2) := by
    simpa using
      is_convex_function_precompose_linearMap_add hh₁_convex (LinearMap.snd ℝ E E) (0 : E)
  -- View `p ↦ h₂.toEReal (p.1 - p.2)` as precomposition with the difference map.
  have hDifference :
      is_convex_function (fun p : E × E ↦ (Real.toEReal ∘ h₂) (p.1 - p.2)) := by
    simpa using
      is_convex_function_precompose_linearMap_add hh₂_convex
        (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E) (0 : E)
  -- Combine the two convex factors pointwise.
  exact is_convex_function_pointwise_add hSecond hDifference
    (fun p ↦ h₁_ne_bot p.2) (fun p ↦ by simp)

/-- If the first factor attains `⊥`, its infimal convolution with a real-valued
function lifted to `EReal` is everywhere `⊥`. -/
lemma infimalConvolution_eq_bot_of_exists_eq_bot (h₁ : E → EReal) (h₂ : E → ℝ)
    (u : E) (hu : h₁ u = ⊥) (x : E) :
    (h₁ □ (Real.toEReal ∘ h₂)) x = ⊥ := by
  -- Use the witness `u` in the defining infimum.
  rw [infimal_convolution_apply]
  apply le_antisymm
  · exact iInf_le_of_le u (by simpa [hu])
  · exact bot_le

/-- The infimal convolution of a proper convex extended-real-valued function with
a real-valued convex function lifted to `EReal` is convex. -/
theorem infimal_convolution_is_convex_of_proper (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂) :
    is_convex_function (h₁ □ (Real.toEReal ∘ h₂)) := by
  -- Build the jointly convex kernel.
  have hKernel :
      is_convex_function (fun p : E × E ↦ h₁ p.2 + (Real.toEReal ∘ h₂) (p.1 - p.2)) :=
    infimalConvolutionKernelConvex h₁ h₂ hh₁_convex hh₂ hh₁_proper.ne_bot
  -- Apply partial minimization in the second variable and rewrite the result.
  simpa [infimal_convolution_apply] using
    partial_iInf_is_convex_function
      (f := fun p : E × E ↦ h₁ p.2 + (Real.toEReal ∘ h₂) (p.1 - p.2)) hKernel

/-- The infimal convolution of a convex extended-real-valued function with a
real-valued convex function lifted to `EReal` is convex. -/
theorem infimal_convolution_is_convex (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂) :
    is_convex_function (h₁ □ (Real.toEReal ∘ h₂)) := by
  by_cases hBot : ∃ u, h₁ u = ⊥
  · rcases hBot with ⟨u, hu⟩
    -- Collapse the infimal convolution to the constant-bottom function.
    have hCollapse : (h₁ □ (Real.toEReal ∘ h₂) : E → EReal) = fun _ : E ↦ (⊥ : EReal) := by
      funext x
      exact infimalConvolution_eq_bot_of_exists_eq_bot h₁ h₂ u hu x
    rw [hCollapse, is_convex_function_iff_convex_real_epigraph]
    simpa using (convex_univ : Convex ℝ (Set.univ : Set (E × ℝ)))
  · by_cases hDomain : (effective_domain h₁).Nonempty
    · -- Recover properness from the nonempty domain and the absence of `⊥`.
      have hneBot : ∀ x, h₁ x ≠ ⊥ := by
        intro x hx
        exact hBot ⟨x, hx⟩
      have hProper : IsProperExtendedRealFunction h₁ := {
        ne_bot := hneBot
        effective_domain_nonempty := hDomain
      }
      exact infimal_convolution_is_convex_of_proper h₁ h₂ hProper hh₁_convex hh₂
    · -- The remaining case is the constant-`⊤` function.
      have hTop : ∀ x, h₁ x = ⊤ :=
        forall_eq_top_of_not_effectiveDomain_nonempty h₁ hDomain
      have hCollapse : (h₁ □ (Real.toEReal ∘ h₂) : E → EReal) = fun _ : E ↦ (⊤ : EReal) := by
        funext x
        rw [infimal_convolution_apply]
        simp [hTop]
      rw [hCollapse, is_convex_function_iff_convex_real_epigraph]
      simpa using (convex_empty : Convex ℝ (∅ : Set (E × ℝ)))

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → EReal) (ω : E → ℝ)
variable (hreal : ∀ x, ∃ r : ℝ, (f □ ω.toEReal) x = (r : EReal))

include hreal in
/-- If the kernel is affine and the infimal convolution is everywhere finite,
its real part is affine with the same linear part. -/
lemma infimalConvolution_toReal_eq_affine_of_kernel_eq_affine
    (b : E →L[ℝ] ℝ)
    (hω_affine : ∀ x, ω x = b x + ω 0) :
    ∀ x, ((f □ ω.toEReal) x).toReal = b x + ((f □ ω.toEReal) 0).toReal := by
  intro x
  let φ : E → EReal := fun y ↦ f y + (((-b y + ω 0 : ℝ) : EReal))
  have hx :
      (f □ ω.toEReal) x = ((b x : ℝ) : EReal) + ⨅ y, φ y := by
    -- Rewrite the kernel by its affine normal form, then pull the finite `b x` term past `⨅`.
    rw [infimal_convolution_apply]
    calc
      ⨅ y, f y + ω.toEReal (x - y)
          = ⨅ y, f y + ((((b (x - y) + ω 0 : ℝ)) : EReal)) := by
              refine iInf_congr (fun y ↦ ?_)
              rw [Function.toEReal_apply, hω_affine (x - y)]
      _ = ⨅ y, (((b x : ℝ) : EReal) + φ y) := by
            refine iInf_congr (fun y ↦ ?_)
            have hbxy : b (x - y) + ω 0 = b x + (-b y + ω 0) := by
              simp [sub_eq_add_neg, add_left_comm, add_comm]
            rw [hbxy]
            simp [φ, add_left_comm, add_comm]
      _ = ⨅ y, φ y + (b x : ℝ) := by
            refine iInf_congr (fun y ↦ ?_)
            rw [add_comm]
      _ = (⨅ y, φ y) + (b x : EReal) := by
            rw [← iInf_add_real_eq (g := φ) (c := b x)]
      _ = ((b x : ℝ) : EReal) + ⨅ y, φ y := by
            rw [add_comm]
  have hzero :
      (f □ ω.toEReal) 0 = ⨅ y, φ y := by
    -- The same affine rewrite at the origin identifies the shifted infimum.
    rw [infimal_convolution_apply]
    refine iInf_congr (fun y ↦ ?_)
    have hb0y : b (0 - y) + ω 0 = -b y + ω 0 := by
      simp [map_neg, sub_eq_add_neg]
    rw [Function.toEReal_apply, hω_affine (0 - y), hb0y]
  -- Convert the affine `EReal` identity back to the real-valued target using `hreal`.
  calc
    ((f □ ω.toEReal) x).toReal = (((b x : ℝ) : EReal) + (f □ ω.toEReal) 0).toReal := by
      rw [hx, hzero]
    _ = b x + ((f □ ω.toEReal) 0).toReal := by
      rcases hreal 0 with ⟨r0, hr0⟩
      have hsum :
          (((b x : ℝ) : EReal) + (r0 : EReal)) = (((b x + r0 : ℝ) : EReal)) := by
        simp
      rw [hr0, hsum]
      rfl

end

section

variable {E : Type u} [AddGroup E]
variable (f : E → EReal) (ω : E → ℝ)
variable (hreal : ∀ x, ∃ r : ℝ, (f □ ω.toEReal) x = (r : EReal))

/-- An exact minimizer of the slice `v ↦ f v + ω.toEReal (x - v)` realizes
the infimal convolution value at `x`. -/
lemma sliceMinimizer_value_eq_infimalConvolution
    (x u : E)
    (hu : IsMinOn (fun v : E ↦ f v + ω.toEReal (x - v)) Set.univ u) :
    f u + ω.toEReal (x - u) = (f □ ω.toEReal) x := by
  -- Unfold the infimum and use the exact minimizing property in both directions.
  rw [isMinOn_iff] at hu
  rw [infimal_convolution_apply]
  refine le_antisymm ?_ ?_
  · exact le_iInf fun v ↦ hu v (by simp)
  · exact iInf_le _ u

include hreal in
/-- For a finite infimal convolution and any positive error budget `ε`, some
slice value lies strictly below the real infimum at `x` plus `ε`. -/
lemma exists_epsSlice_lt_infimalConvolution
    (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, f u + ω.toEReal (x - u) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal) := by
  rcases hreal x with ⟨rx, hrx⟩
  have hx_lt :
      (f □ ω.toEReal) x <
        ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal) := by
    rw [hrx]
    exact EReal.coe_lt_coe_iff.mpr (by simpa using hε)
  rw [infimal_convolution_apply] at hx_lt
  exact iInf_lt_iff.mp hx_lt

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable (f : E → EReal) (ω : E → ℝ)
variable (hf_convex : is_convex_function f) (hω_convex : ConvexOn ℝ Set.univ ω)
variable (hreal : ∀ x, ∃ r : ℝ, (f □ ω.toEReal) x = (r : EReal))

include hf_convex hω_convex hreal in
/-- The real part of an everywhere-finite infimal convolution of a convex
extended-real function and a convex real kernel is convex. -/
lemma convexOn_infimalConvolution_toReal :
    ConvexOn ℝ Set.univ (fun y ↦ ((f □ ω.toEReal) y).toReal) := by
  have hconvex_infimal : is_convex_function (f □ ω.toEReal) := by
    simpa [Function.toEReal] using
      infimal_convolution_is_convex f ω hf_convex hω_convex
  -- The everywhere-finite hypothesis lets the `toReal` convexity theorem apply globally.
  have hdom_univ : effective_domain (f □ ω.toEReal) = Set.univ := by
    ext y
    rcases hreal y with ⟨r, hr⟩
    rw [mem_effective_domain, hr]
    simp
  rw [← hdom_univ]
  refine convexOn_toReal_of_is_convex_function hconvex_infimal ?_
  intro y _
  rcases hreal y with ⟨r, hr⟩
  rw [hr]
  exact EReal.coe_ne_bot r

end

end

@[expose] public section

section

variable {X : Type*} [AddCommGroup X]

/-- The binary infimal convolution takes the infimum of the sums of the two
function values over all decompositions of `x` as a sum. -/
lemma infimal_convolution_eq_sInf_add (f g : X → EReal) (x : X) :
    (f □ g) x = sInf {z : EReal | ∃ u v : X, u + v = x ∧ z = f u + g v} := by
  rw [infimal_convolution_apply]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨u, v, huv, rfl⟩
    have hv : x - u = v := by rw [← huv, add_comm u v, add_sub_cancel_right]
    exact iInf_le_of_le u (by rw [hv])
  · refine le_iInf fun u => sInf_le ?_
    exact ⟨u, x - u, by rw [add_comm u, sub_add_cancel], rfl⟩

/-- The second summand of a decomposition of `x` parametrizes the infimal
convolution by the objective `g z + f (x - z)`. -/
lemma infimal_convolution_eq_sInf_param (f g : X → EReal) (x : X) :
    (f □ g) x = sInf {r : EReal | ∃ z : X, r = g z + f (x - z)} := by
  rw [infimal_convolution_eq_sInf_add]
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, rfl, rfl⟩
    exact ⟨v, by rw [add_sub_cancel_right, add_comm]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨x - v, v, sub_add_cancel _ _, add_comm _ _⟩

end

/-- The infimal convolution of the extended indicator of `-C` with a bottom-free
function `f` is the infimum of `f` over the translate `C + x` at each point `x`. -/
theorem infimal_convolution_extendedIndicator_neg_eq_sInf_translate
    {X : Type*} [AddCommGroup X] {f : X → EReal} {C : Set X}
    (hbot : ∀ y, f y ≠ ⊥) (x : X) :
    infimal_convolution (extendedIndicator (-C)) f x =
      sInf {r : EReal | ∃ y ∈ Set.image (fun c => c + x) C, r = f y} := by
  trans sInf {r : EReal | ∃ y, r = f y + extendedIndicator (-C) (x - y)}
  · exact infimal_convolution_eq_sInf_param (extendedIndicator (-C)) f x
  · apply le_antisymm
    · apply le_sInf
      rintro r ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      apply sInf_le
      have hmem : x - (c + x) ∈ -C := by
        change -(x - (c + x)) ∈ C
        rwa [neg_sub, add_sub_cancel_right]
      exact ⟨c + x, by rw [extendedIndicator_of_mem hmem, add_zero]⟩
    · apply le_sInf
      rintro r ⟨y, rfl⟩
      by_cases hy : x - y ∈ -C
      · have hyC : y - x ∈ C := by
          change -(x - y) ∈ C at hy
          simpa only [neg_sub] using hy
        rw [extendedIndicator_of_mem hy, add_zero]
        exact sInf_le ⟨y, ⟨y - x, hyC, sub_add_cancel y x⟩, rfl⟩
      · rw [extendedIndicator_of_not_mem hy, EReal.add_top_of_ne_bot (hbot y)]
        exact le_top

/-- Finite-family infimal convolution is the infimum of sums of the values
`f i (u i)` over all indexed decompositions `u` whose sum is `x`. -/
noncomputable def infimalConvolutionFamily {ι X : Type*} [Fintype ι] [AddCommMonoid X]
    (f : ι → X → EReal) (x : X) : EReal :=
  sInf {z : EReal | ∃ u : ι → X, Finset.univ.sum u = x ∧ z = Finset.univ.sum (fun i => f i (u i))}

/-- Evaluation of finite-family infimal convolution is the infimum over the
fiber of the sum map at `x`. -/
lemma infimalConvolutionFamily_apply {ι X : Type*} [Fintype ι] [AddCommMonoid X]
    (f : ι → X → EReal) (x : X) :
    infimalConvolutionFamily f x =
      sInf {z : EReal | ∃ u : ι → X, Finset.univ.sum u = x ∧ z = Finset.univ.sum (fun i => f i (u i))} :=
  rfl

/-- A nonzero target cannot be written as a sum over an empty index type. -/
private lemma no_split_of_isEmpty_of_ne_zero {ι X : Type*} [Fintype ι] [IsEmpty ι]
    [AddCommMonoid X] {x : X} (hx : x ≠ 0) :
    ¬ ∃ u : ι → X, (∑ i, u i) = x := by
  rintro ⟨u, hu⟩
  exact hx (by simpa using hu.symm)

/-- The infimal convolution of an empty finite family is the extended indicator of zero. -/
theorem infimalConvolutionFamily_eq_indicator_of_isEmpty
    {ι X : Type*} [Fintype ι] [IsEmpty ι] [AddCommMonoid X] (f : ι → X → EReal) :
    infimalConvolutionFamily f = extendedIndicator ({0} : Set X) := by
  funext x
  rw [infimalConvolutionFamily_apply]
  by_cases hx : x = 0
  · subst x
    rw [extendedIndicator_of_mem (Set.mem_singleton (0 : X))]
    apply le_antisymm
    · exact sInf_le ⟨fun _ => 0, by simp, by simp⟩
    · apply le_sInf
      rintro z ⟨u, _, rfl⟩
      simp
  · rw [extendedIndicator_of_not_mem (fun h => hx (Set.mem_singleton_iff.mp h))]
    apply top_unique
    apply le_sInf
    rintro z ⟨u, hu, _⟩
    exact (no_split_of_isEmpty_of_ne_zero hx ⟨u, hu⟩).elim

/-- An empty finite family's infimal convolution has value `⊤` away from zero. -/
theorem infimalConvolutionFamily_eq_top_of_isEmpty_of_ne_zero
    {ι X : Type*} [Fintype ι] [IsEmpty ι] [AddCommMonoid X]
    (f : ι → X → EReal) {x : X} (hx : x ≠ 0) :
    infimalConvolutionFamily f x = ⊤ := by
  rw [infimalConvolutionFamily_eq_indicator_of_isEmpty f]
  exact extendedIndicator_of_not_mem (fun h => hx (Set.mem_singleton_iff.mp h))

/-- The infimum of an empty finite family has an attaining split exactly at zero. -/
theorem infimalConvolutionFamily_attains_iff_of_isEmpty
    {ι X : Type*} [Fintype ι] [IsEmpty ι] [AddCommMonoid X]
    (f : ι → X → EReal) (x : X) :
    (∃ u : ι → X, (∑ i, u i) = x ∧ infimalConvolutionFamily f x = ∑ i, f i (u i)) ↔
      x = 0 := by
  constructor
  · rintro ⟨u, hu, _⟩
    simpa using hu.symm
  · rintro rfl
    refine ⟨fun _ => 0, by simp, ?_⟩
    rw [infimalConvolutionFamily_eq_indicator_of_isEmpty f]
    simp

/-- A positive-dimensional real coordinate space contains a nonzero vector. -/
private lemma exists_ne_zero_coordinate_vector
    {n : ℕ} (hn : 0 < n) :
    ∃ xStar : Fin n → ℝ, xStar ≠ 0 := by
  classical
  let i : Fin n := ⟨0, hn⟩
  refine ⟨Pi.single i 1, ?_⟩
  intro h
  have hi := congrFun h i
  simpa using hi

/-- An empty sum cannot decompose every vector in positive dimension. -/
private lemma not_forall_exists_empty_split
    {n : ℕ} (hn : 0 < n) :
    ¬ (∀ xStar : Fin n → ℝ,
        ∃ xStarFamily : Fin 0 → Fin n → ℝ, (∑ i, xStarFamily i) = xStar) := by
  intro hall
  obtain ⟨x, hx⟩ := exists_ne_zero_coordinate_vector hn
  exact no_split_of_isEmpty_of_ne_zero hx (hall x)

/-- The infimal convolution of an empty family cannot attain at every vector in
a positive-dimensional real coordinate space. -/
private lemma not_forall_attains_empty_family
    {n : ℕ} (hn : 0 < n) (g : Fin 0 → (Fin n → ℝ) → EReal) :
    ¬ (∀ xStar : Fin n → ℝ,
        ∃ xStarFamily : Fin 0 → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            infimalConvolutionFamily g xStar =
              ∑ i, g i (xStarFamily i)) := by
  intro hall
  apply not_forall_exists_empty_split hn
  intro x
  obtain ⟨u, hu, _⟩ := hall x
  exact ⟨u, hu⟩

/-- For an empty family in positive dimension there is a vector without an attaining split. -/
private lemma exists_nonattaining_empty_family
    {n : ℕ} (hn : 0 < n) (g : Fin 0 → (Fin n → ℝ) → EReal) :
    ∃ xStar : Fin n → ℝ,
      ¬ ∃ xStarFamily : Fin 0 → Fin n → ℝ,
        (∑ i, xStarFamily i) = xStar ∧
          infimalConvolutionFamily g xStar =
            ∑ i, g i (xStarFamily i) := by
  obtain ⟨x, hx⟩ := exists_ne_zero_coordinate_vector hn
  exact ⟨x, fun h => hx ((infimalConvolutionFamily_attains_iff_of_isEmpty g x).mp h)⟩

/-- The alternative between value `⊤` and an attaining split gives a split at
every point whose infimal-convolution value is below `⊤`. -/
private lemma attains_of_ne_top_of_top_or_attains
    {n m : ℕ} (g : Fin m → (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ)
    (hTopOrAttained :
      infimalConvolutionFamily g xStar = ⊤ ∨
        ∃ xStarFamily : Fin m → Fin n → ℝ,
          (∑ i, xStarFamily i) = xStar ∧
            (∑ i, g i (xStarFamily i)) = infimalConvolutionFamily g xStar)
    (htop : infimalConvolutionFamily g xStar ≠ (⊤ : EReal)) :
    ∃ xStarFamily : Fin m → Fin n → ℝ,
      (∑ i, xStarFamily i) = xStar ∧
        infimalConvolutionFamily g xStar = ∑ i, g i (xStarFamily i) := by
  rcases hTopOrAttained with htopEq | hAttained
  · exact (htop htopEq).elim
  · rcases hAttained with ⟨xStarFamily, hsum, hval⟩
    refine ⟨xStarFamily, hsum, ?_⟩
    simpa using hval.symm

/-- A head vector and a tail split assemble into a full split, with objective
equal to the sum of the head value and the tail objective. -/
private lemma exists_split_succ_of_head_tail {k : ℕ} {X : Type*} [AddCommMonoid X]
    (f : Fin (k + 1) → X → EReal) {x u v : X} (tail : Fin k → X)
    (huv : u + v = x) (htail : (∑ j, tail j) = v) :
    ∃ w : Fin (k + 1) → X, (∑ i, w i) = x ∧
      (∑ i, f i (w i)) = f 0 u + ∑ j : Fin k, f j.succ (tail j) := by
  refine ⟨Fin.cases u tail, ?_, ?_⟩
  · simpa only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, htail] using huv
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]

/-- The binary infimal convolution of a head function and the finite convolution
of the tail is bounded above by the full finite-family infimal convolution. -/
theorem infimal_convolution_le_family_succ {k : ℕ} {X : Type*} [AddCommGroup X]
    (f : Fin (k + 1) → X → EReal) (x : X) :
    (f 0 □ infimalConvolutionFamily (fun j : Fin k => f j.succ)) x ≤
      infimalConvolutionFamily f x := by
  rw [infimal_convolution_eq_sInf_add, infimalConvolutionFamily_apply f x]
  refine le_sInf ?_
  rintro _ ⟨w, hw, rfl⟩
  let v := ∑ j : Fin k, w j.succ
  have huv : w 0 + v = x := (Fin.sum_univ_succ w).symm.trans hw
  have htail : infimalConvolutionFamily (fun j : Fin k => f j.succ) v ≤
      ∑ j : Fin k, f j.succ (w j.succ) :=
    sInf_le ⟨fun j => w j.succ, rfl, rfl⟩
  obtain ⟨u, _, hvalue⟩ :=
    exists_split_succ_of_head_tail f (fun j => w j.succ) huv rfl
  have hsums : (∑ i, f i (u i)) = ∑ i, f i (w i) := by
    rw [hvalue, Fin.sum_univ_succ (f := fun i => f i (w i))]
  refine le_trans (b := f 0 (w 0) + infimalConvolutionFamily (fun j : Fin k => f j.succ) v) ?_ ?_
  · exact sInf_le ⟨w 0, v, huv, rfl⟩
  · rw [← hsums, hvalue]
    exact add_le_add_right htail _

/-- If a finite family has a nonempty index type and its infimal convolution at `x`
equals `⊤`, there is a decomposition of `x` whose sum of function values equals `⊤`. -/
lemma infimalConvolutionFamily_attains_of_eq_top {ι X : Type*} [Fintype ι] [AddCommMonoid X]
    (hι : Nonempty ι) {f : ι → X → EReal} (x : X)
    (htop : infimalConvolutionFamily f x = ⊤) :
    ∃ u : ι → X, Finset.univ.sum u = x ∧
      infimalConvolutionFamily f x = Finset.univ.sum (fun i => f i (u i)) := by
  classical
  obtain ⟨i₀⟩ := hι
  let u : ι → X := fun i => if i = i₀ then x else 0
  have hsum : Finset.univ.sum u = x := by
    calc
      Finset.univ.sum u = u i₀ := Finset.sum_eq_single i₀
        (fun i _ hi => if_neg hi) (by simp)
      _ = x := by simp [u]
  refine ⟨u, hsum, le_antisymm ?_ ?_⟩
  · rw [infimalConvolutionFamily_apply]
    exact sInf_le ⟨u, hsum, rfl⟩
  · rw [htop]
    exact le_top

/-- The finite-family convolution on `Fin 2` agrees with binary infimal
convolution, with `f` at index zero and `g` at index one. -/
lemma infimal_convolution_eq_family_two {X : Type*} [AddCommGroup X]
    (f g : X → EReal) :
    (f □ g) = infimalConvolutionFamily (fun i : Fin 2 => if i = 0 then f else g) := by
  funext x
  rw [infimal_convolution_eq_sInf_add, infimalConvolutionFamily_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨fun i => if i = 0 then u else v, by simpa [Fin.sum_univ_two] using huv,
      by simp [Fin.sum_univ_two]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w 0, w 1, by simpa [Fin.sum_univ_two] using hw, by simp [Fin.sum_univ_two]⟩

/-- The finite-family infimal convolution of proper convex functions on a real
coordinate space is convex on the whole space. -/
theorem convexFunctionOn_inf_sum_of_proper {n m : Nat}
    {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    ConvexFunctionOn Set.univ (infimalConvolutionFamily f) := by
  classical
  apply (convexFunctionOn_univ_iff_strict_inequality (f := infimalConvolutionFamily f)).mpr
  intro x y α β t hx hy ht0 ht1
  rw [infimalConvolutionFamily_apply, sInf_lt_iff] at hx hy
  obtain ⟨_, ⟨u, hu, rfl⟩, hα⟩ := hx
  obtain ⟨_, ⟨v, hv, rfl⟩, hβ⟩ := hy
  let w : Fin m → Fin n → ℝ := fun i => (1 - t) • u i + t • v i
  have hw : Finset.univ.sum w = (1 - t) • x + t • y := by
    simp only [w, Finset.sum_add_distrib, ← Finset.smul_sum, hu, hv]
  have hbot (z : Fin m → Fin n → ℝ) :
      Finset.univ.sum (fun i => f i (z i)) ≠ ⊥ :=
    EReal.finset_sum_ne_bot _ _ (fun i _ => (hf i).2.2 _ (Set.mem_univ _))
  have hsum : Finset.univ.sum (fun i => f i (w i)) ≤
      (((1 - t : ℝ) : EReal) * Finset.univ.sum (fun i => f i (u i)) +
        (t : EReal) * Finset.univ.sum (fun i => f i (v i))) := by
    rw [EReal.mul_finset_sum_of_nonneg_of_ne_top _ (EReal.coe_pos.mpr (sub_pos.mpr ht1)).le
        (EReal.coe_ne_top _) Finset.univ,
      EReal.mul_finset_sum_of_nonneg_of_ne_top _ (EReal.coe_pos.mpr ht0).le
        (EReal.coe_ne_top _) Finset.univ, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact segment_inequality_f_univ (hf i).1 (fun z => (hf i).2.2 z (Set.mem_univ z))
      (u i) (v i) t ht0 ht1
  have huReal := EReal.coe_toReal (ne_top_of_lt hα) (hbot u)
  have hvReal := EReal.coe_toReal (ne_top_of_lt hβ) (hbot v)
  have hαReal : (Finset.univ.sum (fun i => f i (u i))).toReal < α :=
    EReal.coe_lt_coe_iff.mp (by rwa [huReal])
  have hβReal : (Finset.univ.sum (fun i => f i (v i))).toReal < β :=
    EReal.coe_lt_coe_iff.mp (by rwa [hvReal])
  have hle : infimalConvolutionFamily f ((1 - t) • x + t • y) ≤
      Finset.univ.sum (fun i => f i (w i)) := by
    rw [infimalConvolutionFamily_apply]
    exact sInf_le ⟨w, hw, rfl⟩
  refine hle.trans_lt (hsum.trans_lt ?_)
  rw [← huReal, ← hvReal]
  exact ereal_convex_combo_lt_of_lt hαReal hβReal ht0 ht1

/-- For a finite family of proper convex functions on a real coordinate space,
the infimum over decompositions of each point of the supremum of the component values
is convex on the whole space. -/
theorem convexFunctionOn_inf_iSup_of_proper {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i)) :
    ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real)))
      (fun x =>
        sInf { z : EReal |
          ∃ x' : Fin m → (Fin n → Real),
            (Finset.univ.sum (fun i => x' i) = x) ∧
              z = iSup (fun i : Fin m => f i (x' i)) }) := by
  let A : (Fin m → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Finset.univ.sum (fun i => LinearMap.proj i)
  have hA (u : Fin m → Fin n → ℝ) : A u = Finset.univ.sum (fun i => u i) := by
    simp only [A, LinearMap.sum_apply, LinearMap.proj_apply]
  have hsup : is_convex_function (fun u : Fin m → Fin n → ℝ => iSup (fun i => f i (u i))) := by
    apply is_convex_function_iSup (f := fun i (u : Fin m → Fin n → ℝ) => f i (u i))
    intro i
    let p : (Fin m → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.proj i
    exact is_convex_function_precompose_affineMap
      ((convexFunctionOn_univ_iff_is_convex_function (f i)).1 (hf i).1) p.toAffineMap
  apply (convexFunctionOn_univ_iff_is_convex_function _).2
  have heq :
      fiberInfimum A (fun u => iSup (fun i => f i (u i))) =
        (fun x => sInf {z : EReal | ∃ u : Fin m → Fin n → ℝ,
          Finset.univ.sum (fun i => u i) = x ∧ z = iSup (fun i => f i (u i))}) := by
    funext x
    rw [fiberInfimum_apply]
    simp only [hA]
  rw [← heq]
  exact is_convex_function_fiberInfimum_linearMap A hsup

/-- The infimal convolution is bounded above by the translate `f (x - a)`. -/
lemma infimal_convolution_extendedIndicator_singleton_le {X : Type*} [AddCommGroup X] (f : X → EReal)
    (a : X) :
    ∀ x, (f □ extendedIndicator ({a} : Set X)) x ≤ f (x - a) := by
  intro x
  rw [infimal_convolution_eq_sInf_add]
  exact sInf_le ⟨x - a, a, sub_add_cancel _ _, by simp⟩

/-- The translate `f (x - a)` is a lower bound when `f` never takes the value `⊥`. -/
lemma le_infimal_convolution_extendedIndicator_singleton {X : Type*} [AddCommGroup X] (f : X → EReal)
    (a : X) (hf : ∀ x, f x ≠ (⊥ : EReal)) :
    ∀ x, f (x - a) ≤ (f □ extendedIndicator ({a} : Set X)) x := by
  intro x
  rw [infimal_convolution_eq_sInf_add]
  refine le_sInf ?_
  rintro _ ⟨u, v, rfl, rfl⟩
  by_cases hv : v = a
  · subst v
    simp
  · rw [extendedIndicator_of_not_mem (by simpa using hv), EReal.add_top_of_ne_bot (hf u)]
    exact le_top

/-- Infimal convolution with the extended indicator of a singleton translates
a bottom-free function by the point of the singleton. -/
lemma infimal_convolution_extendedIndicator_singleton {X : Type*} [AddCommGroup X]
    (f : X → EReal) (a : X) (hf : ∀ x, f x ≠ ⊥) :
    (f □ extendedIndicator ({a} : Set X)) = (fun x => f (x - a)) := by
  funext x
  exact le_antisymm (infimal_convolution_extendedIndicator_singleton_le f a x)
    (le_infimal_convolution_extendedIndicator_singleton f a hf x)

/-- Convolving a reflected bottom-free function with the extended indicator of
a singleton gives `f (x - z)` at `z`. -/
private lemma infimal_convolution_reflection_indicator_inner {X : Type*} [AddCommGroup X]
    (f : X → EReal) (x z : X)
    (hf : ∀ y, f y ≠ (⊥ : EReal)) :
    infimal_convolution (fun y => f (-y))
        (extendedIndicator ({x} : Set X)) z =
      f (x - z) := by
  classical
  have hf' : ∀ y, (fun y => f (-y)) y ≠ (⊥ : EReal) := by
    intro y
    simpa using hf (-y)
  have h :=
    infimal_convolution_extendedIndicator_singleton (f := fun y => f (-y)) (a := x) (hf := hf')
  have hz := congrArg (fun hfun => hfun z) h
  simpa [neg_sub] using hz

/-- The infimum of the sum with a reflected singleton convolution equals the
infimum of the sum with the translated function. -/
private lemma infimal_convolution_reflection_indicator_finalize {X : Type*} [AddCommGroup X]
    (f g : X → EReal) (hf : ∀ y, f y ≠ (⊥ : EReal)) :
    ∀ x : X,
      sInf { r : EReal |
        ∃ z : X,
          r = g z +
            infimal_convolution (fun y => f (-y))
              (extendedIndicator ({x} : Set X)) z } =
        sInf { r : EReal | ∃ z : X, r = g z + f (x - z) } := by
  classical
  intro x
  have hset :
      { r : EReal |
          ∃ z : X,
            r = g z +
              infimal_convolution (fun y => f (-y))
                (extendedIndicator ({x} : Set X)) z } =
        { r : EReal | ∃ z : X, r = g z + f (x - z) } := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      have hz := infimal_convolution_reflection_indicator_inner (f := f) (x := x) (z := z) hf
      refine ⟨z, ?_⟩
      simp [hz]
    · rintro ⟨z, rfl⟩
      have hz := infimal_convolution_reflection_indicator_inner (f := f) (x := x) (z := z) hf
      refine ⟨z, ?_⟩
      simp [hz]
  simp [hset]

/-- Infimal convolution can be evaluated by convolving the reflection of a
bottom-free first function with the singleton indicator centered at the evaluation point. -/
theorem infimal_convolution_reflection_indicator {X : Type*} [AddCommGroup X]
    (f g : X → EReal) (hf : ∀ y, f y ≠ (⊥ : EReal)) :
    ∀ x : X,
      infimal_convolution f g x =
        sInf { r : EReal |
          ∃ z : X,
            r = g z +
              infimal_convolution (fun y => f (-y))
                (extendedIndicator ({x} : Set X)) z } := by
  intro x
  calc
    infimal_convolution f g x =
        sInf { r : EReal | ∃ z : X, r = g z + f (x - z) } := by
          simpa using (infimal_convolution_eq_sInf_param (f := f) (g := g) x)
    _ = sInf { r : EReal |
          ∃ z : X,
            r = g z +
              infimal_convolution (fun y => f (-y))
                (extendedIndicator ({x} : Set X)) z } := by
          symm
          simpa using
            (infimal_convolution_reflection_indicator_finalize (f := f) (g := g) (hf := hf) x)

/-- The effective domain of the infimal convolution of two bottom-free functions
is contained in the sum of their effective domains. -/
lemma effective_domain_infimal_convolution_subset_sum {X : Type*} [AddCommGroup X]
    (f g : X → EReal) (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    effective_domain (f □ g) ⊆ Set.image2 (fun x y => x + y)
      (effective_domain f) (effective_domain g) := by
  intro x hx
  rw [mem_effective_domain, infimal_convolution_eq_sInf_add, sInf_lt_iff] at hx
  obtain ⟨_, ⟨u, v, huv, rfl⟩, hlt⟩ := hx
  have hu : f u < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    hlt.ne (by rw [h, EReal.top_add_of_ne_bot (hg v)])
  have hv : g v < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    hlt.ne (by rw [h, EReal.add_top_of_ne_bot (hf u)])
  exact ⟨u, mem_effective_domain.mpr hu, v, mem_effective_domain.mpr hv, huv⟩

/-- Every sum of points from the two effective domains belongs to the effective
domain of their infimal convolution. -/
lemma sum_effective_domain_subset_infimal_convolution {X : Type*} [AddCommGroup X]
    (f g : X → EReal) :
    Set.image2 (fun x y => x + y) (effective_domain f) (effective_domain g) ⊆
      effective_domain (f □ g) := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  rw [mem_effective_domain, infimal_convolution_eq_sInf_add]
  refine lt_of_le_of_lt (b := f u + g v) ?_
    (EReal.add_lt_top (mem_effective_domain.mp hu).ne (mem_effective_domain.mp hv).ne)
  exact sInf_le ⟨u, v, rfl, rfl⟩

/-- For two bottom-free functions, the effective domain of infimal convolution
is the sum of the two effective domains. -/
lemma effective_domain_infimal_convolution_eq_sum {X : Type*} [AddCommGroup X]
    (f g : X → EReal) (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    effective_domain (f □ g) =
      Set.image2 (fun x y => x + y) (effective_domain f) (effective_domain g) :=
  Set.Subset.antisymm (effective_domain_infimal_convolution_subset_sum f g hf hg)
    (sum_effective_domain_subset_infimal_convolution f g)

end

/-- For a finite family of proper convex functions, the infimal convolution of their
right scalar multiples with nonnegative weights is the infimum of weighted values over tuples
whose weighted sum is the evaluation point. -/
public lemma infimalConvolutionFamily_rightScalarMultiple_eq_sInf
    {n : Nat} {ι : Type*} [Fintype ι]
    {f : ι → (Fin n → Real) → EReal} {lam : ι → Real}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i))
    (hlam : ∀ i, 0 ≤ lam i) :
    ∀ x : Fin n → Real,
      infimalConvolutionFamily (fun i => rightScalarMultiple (f i) (lam i)) x =
        sInf { z : EReal |
          ∃ x' : ι → (Fin n → Real),
            (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
            z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) } := by
  classical
  intro x
  let A : Set EReal :=
    { z : EReal |
      ∃ y : ι → (Fin n → Real),
        (Finset.univ.sum (fun i => y i) = x) ∧
        z = Finset.univ.sum (fun i => rightScalarMultiple (f i) (lam i) (y i)) }
  let B : Set EReal :=
    { z : EReal |
      ∃ x' : ι → (Fin n → Real),
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) }
  have hle : sInf A ≤ sInf B := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨x', hsumx, rfl⟩
    refine sInf_le ?_
    refine ⟨fun i => lam i • x' i, ?_, ?_⟩
    · simpa using hsumx
    · refine Finset.sum_congr rfl ?_
      intro i hi
      simpa using
        (rightScalarMultiple_smul_eq (x := x' i) (hf i).2.1 (hlam i)).symm
  have hge : sInf B ≤ sInf A := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨y, hsumy, rfl⟩
    by_cases hztop :
        Finset.univ.sum (fun i => rightScalarMultiple (f i) (lam i) (y i)) = ⊤
    · simp [hztop]
    · have hy_zero : ∀ i, lam i = 0 → y i = 0 := by
        intro i hli
        by_contra hne
        have hne_epi :
            Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (f i)) := (hf i).2.1
        have hval := rightScalarMultiple_zero_eval (f := f i) hne_epi (y i)
        have htop_term :
            rightScalarMultiple (f i) (lam i) (y i) = ⊤ := by
          simp [hli, hne, hval]
        have hbot :
            ∀ j ∈ Finset.univ,
              rightScalarMultiple (f j) (lam j) (y j) ≠ ⊥ := by
          intro j hj
          by_cases hlj : lam j = 0
          · have hne_epi :
              Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (f j)) := (hf j).2.1
            by_cases hy : y j = 0
            · simp [hlj, hy, rightScalarMultiple_zero_eval (f := f j) hne_epi]
            · simp [hlj, hy, rightScalarMultiple_zero_eval (f := f j) hne_epi]
          · have hpos : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm hlj)
            have hval :=
              rightScalarMultiple_pos (f := f j) (lam := lam j) (_hf := (hf j).1)
                (hlam := hpos) (x := y j)
            have hnotbot :
                f j ((lam j)⁻¹ • y j) ≠ ⊥ := (hf j).2.2 _ (by simp)
            have hmul :
                ((lam j : Real) : EReal) * f j ((lam j)⁻¹ • y j) ≠ ⊥ :=
              ereal_mul_ne_bot_of_pos hpos hnotbot
            simpa [hval] using hmul
        have hsum_top :
            Finset.univ.sum (fun j => rightScalarMultiple (f j) (lam j) (y j)) = ⊤ := by
          exact
            sum_eq_top_of_term_top (s := Finset.univ)
              (f := fun j => rightScalarMultiple (f j) (lam j) (y j))
              (i := i) (by simp) htop_term hbot
        exact hztop hsum_top
      let x' : ι → (Fin n → Real) := fun i =>
        if h : lam i = 0 then 0 else (lam i)⁻¹ • y i
      have hsumx' :
          Finset.univ.sum (fun i => lam i • x' i) =
            Finset.univ.sum (fun i => y i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hli : lam i = 0
        · have hy : y i = 0 := hy_zero i hli
          simp [x', hli, hy]
        · simp [x', hli, smul_smul]
      have hsumx : Finset.univ.sum (fun i => lam i • x' i) = x := by
        simpa [hsumx'] using hsumy
      have hsumz :
          Finset.univ.sum (fun i => rightScalarMultiple (f i) (lam i) (y i)) =
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hli : lam i = 0
        · have hy : y i = 0 := hy_zero i hli
          have hne_epi :
              Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (f i)) := (hf i).2.1
          simp [x', hli, hy, rightScalarMultiple_zero_eval (f := f i) hne_epi]
        · have hy : y i = lam i • x' i := by
            simp [x', hli, smul_smul]
          have hterm :=
            rightScalarMultiple_smul_eq (x := x' i) (hf i).2.1 (hlam i)
          simpa [hy] using hterm
      have hzmem :
          Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) ∈ B := by
        refine ⟨x', hsumx, rfl⟩
      have hzle :
          sInf B ≤
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
        exact sInf_le hzmem
      simpa [hsumz] using hzle
  have hEq : sInf A = sInf B := le_antisymm hle hge
  rw [infimalConvolutionFamily_apply]
  exact hEq

@[expose] public section

/-- Infimal convolution in the second coordinate, holding the first coordinate fixed. -/
noncomputable def partialInfimalConvolution {Y Z : Type*} [AddCommGroup Z]
    (f g : Y × Z → EReal) : Y × Z → EReal :=
  fun yz => sInf {r : EReal | ∃ u : Z, r = f (yz.1, yz.2 - u) + g (yz.1, u)}

/-- Evaluating partial infimal convolution takes the infimum of the sums of values over
all decompositions of the second coordinate, with the first coordinate held fixed. -/
theorem partialInfimalConvolution_apply {Y Z : Type*} [AddCommGroup Z]
    (f g : Y × Z → EReal) (yz : Y × Z) :
    partialInfimalConvolution f g yz =
      sInf {r : EReal | ∃ u : Z, r = f (yz.1, yz.2 - u) + g (yz.1, u)} :=
  rfl

/-- The slice of a partial infimal convolution at a fixed first coordinate is the
ordinary infimal convolution of the corresponding slices. -/
theorem partialInfimalConvolution_eq_infimal_convolution {Y Z : Type*} [AddCommGroup Z]
    (f g : Y × Z → EReal) (y : Y) (z : Z) :
    partialInfimalConvolution f g (y, z) =
      infimal_convolution (fun v => f (y, v)) (fun v => g (y, v)) z := by
  simpa only [partialInfimalConvolution_apply, Prod.fst, Prod.snd, add_comm] using
    (infimal_convolution_eq_sInf_param (fun v => f (y, v)) (fun v => g (y, v)) z).symm

private lemma mem_unitScaleConvolutionSlice_of_exact_sum {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
              μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                (lam, x1, μ1) ∈ K1 ∧ (lam, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x x1 x2 : Fin n → Real} {μ : EReal},
      x1 + x2 = x → μ = f1 x1 + f2 x2 → (x, μ) ∈ F := by
  dsimp only
  intro x x1 x2 μ hsum hμ
  exact ⟨f1 x1, f2 x2, x1, x2, hμ, hsum.symm,
    ⟨zero_le_one, (rightScalarMultiple_one_eq hf1.1 x1).le⟩,
    ⟨zero_le_one, (rightScalarMultiple_one_eq hf2.1 x2).le⟩⟩

private lemma exists_sum_le_of_mem_unitScaleConvolutionSlice {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
              μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                (lam, x1, μ1) ∈ K1 ∧ (lam, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x : Fin n → Real} {μ : EReal}, (x, μ) ∈ F →
      ∃ x1 x2 : Fin n → Real, x1 + x2 = x ∧ f1 x1 + f2 x2 ≤ μ := by
  dsimp only
  intro x μ h
  obtain ⟨μ1, μ2, x1, x2, hμ, hx, h1, h2⟩ := h
  have h1' := (mem_rightScalarMultipleEpigraph.mp h1).2
  have h2' := (mem_rightScalarMultipleEpigraph.mp h2).2
  rw [rightScalarMultiple_one_eq hf1.1] at h1'
  rw [rightScalarMultiple_one_eq hf2.1] at h2'
  change μ = μ1 + μ2 at hμ
  refine ⟨x1, x2, hx.symm, ?_⟩
  rw [hμ]
  exact add_le_add h1' h2'

private lemma sInf_unitScaleConvolutionSlice_eq_sInf_add {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
              μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                (lam, x1, μ1) ∈ K1 ∧ (lam, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ x : Fin n → Real,
      sInf { μ : EReal | (x, μ) ∈ F } =
        sInf { z : EReal |
          ∃ x1 x2 : Fin n → Real, x1 + x2 = x ∧ z = f1 x1 + f2 x2 } := by
  dsimp only
  intro x
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨x1, x2, hsum, rfl⟩
    exact sInf_le (mem_unitScaleConvolutionSlice_of_exact_sum hf1 hf2 hsum rfl)
  · refine le_sInf ?_
    intro μ hμ
    obtain ⟨x1, x2, hx, hle⟩ := exists_sum_le_of_mem_unitScaleConvolutionSlice hf1 hf2 hμ
    refine le_trans (b := f1 x1 + f2 x2) ?_ hle
    exact sInf_le ⟨x1, x2, hx, rfl⟩

/-- Adding the scaled epigraph triples and taking the infimum of the heights at scale one
gives the infimal convolution of two proper convex functions. -/
theorem infimalConvolution_eq_inf_unitScaleEpigraphSum {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
              μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                (lam, x1, μ1) ∈ K1 ∧ (lam, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    let f : (Fin n → Real) → EReal :=
      fun x => sInf { μ : EReal | (x, μ) ∈ F }
    f = infimal_convolution f1 f2 := by
  funext x
  exact (sInf_unitScaleConvolutionSlice_eq_sInf_add hf1 hf2 x).trans
    (infimal_convolution_eq_sInf_add f1 f2 x).symm
