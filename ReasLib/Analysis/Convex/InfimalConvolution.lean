/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Data.EReal.Basic
public import ReasLib.Data.EReal.Supremum
public import ReasLib.Analysis.Convex.PartialInfimum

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
