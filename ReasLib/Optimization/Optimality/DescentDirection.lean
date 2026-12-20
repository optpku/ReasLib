/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import ReasLib.Analysis.Convex.EffectiveDomain

/-!
# Descent directions for extended-real-valued functions

For a `]-∞,+∞]`-valued function, strict descent at a finite base point means that every step
along a sufficiently short positive ray strictly lowers the function value.
The directional-quotient notion requires a nonzero direction along which the right difference
quotient has a strictly negative limit in `EReal` as the step size tends to zero from the right.
-/

open Filter
open scoped Topology

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- A nonzero direction `d` is a descent direction of `f` at `x` when the right difference
quotient `(f (x + α • d) - f x) / α` has a negative limit in `EReal` as `α → 0⁺`. -/
public def is_descent_direction_at (f : E → EReal) (x d : E) : Prop :=
  d ≠ 0 ∧
    ∃ ℓ : EReal,
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
        ℓ < 0

/-- A descent direction is equivalently a nonzero direction admitting a negative right-limit
of the right directional difference quotient of `f` at `x`, formed with step sizes `α > 0`. -/
public theorem is_descent_direction_at_iff
    {f : E → EReal} {x d : E} :
    is_descent_direction_at f x d ↔
      d ≠ 0 ∧
        ∃ ℓ : EReal,
          Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
            ℓ < 0 := by
  rfl

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A negative directional difference quotient at a positive step gives strict decrease when
the initial function value is neither bottom nor top. -/
public lemma lt_of_diffQuotient_neg
    (f : E → EReal) {x d : E} {t : ℝ}
    (hfx_bot : f x ≠ ⊥) (hfx_top : f x ≠ ⊤) (ht : 0 < t)
    (hq : (f (x + t • d) - f x) / (t : EReal) < 0) :
    f (x + t • d) < f x := by
  -- Multiply the quotient inequality by the positive step, then rewrite the negative difference as
  -- a strict comparison of the two function values.
  have htE : (0 : EReal) < (t : EReal) := by
    exact_mod_cast ht
  have hdiff : f (x + t • d) - f x < (0 : EReal) := by
    rw [EReal.div_lt_iff htE (by simp)] at hq
    simpa using hq
  have hlt : f (x + t • d) < (0 : EReal) + f x := by
    exact (EReal.sub_lt_iff (.inl hfx_bot) (.inl hfx_top)).1 hdiff
  simpa using hlt

/-- A descent direction at an interior point of the effective domain of a function that never
takes bottom gives strict decrease throughout a sufficiently short positive ray, whose points
remain in the effective domain. -/
public theorem exists_strict_decrease_along_descent_direction
    (f : E → EReal) (x d : E) (h_ne_bot : ∀ y, f y ≠ ⊥)
    (hx : x ∈ interior (effective_domain f))
    (hd : is_descent_direction_at f x d) :
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε →
      x + t • d ∈ effective_domain f ∧ f (x + t • d) < f x := by
  -- Unpack the descent-direction hypothesis into a negative right-limit for the quotient.
  rw [is_descent_direction_at_iff] at hd
  rcases hd with ⟨hd0, ℓ, hqTendsto, hℓneg⟩
  -- Record the endpoint side conditions needed for the quotient-to-value comparison.
  have hx_dom : x ∈ effective_domain f := interior_subset hx
  have hfx_top : f x ≠ ⊤ := (mem_effective_domain.mp hx_dom).ne
  have hfx_bot : f x ≠ ⊥ := h_ne_bot x
  -- Keep a short ray inside the effective domain using interior membership at `x`.
  obtain ⟨εdom, hεdom_pos, hεdom⟩ :=
    exists_smallRightInterval_ray_subset_effectiveDomain (f := f) (x := x) (d := d) hx hd0
  let q : ℝ → EReal := fun t ↦ (f (x + t • d) - f x) / (t : EReal)
  -- The quotient stays negative on some punctured right-neighborhood of `0`.
  have hnegEvent : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t < 0 := by
    simpa [q] using hqTendsto.eventually (isOpen_Iio.mem_nhds hℓneg)
  have hnegMem : {t : ℝ | q t < 0} ∈ 𝓝[>] (0 : ℝ) := by
    simpa [q] using! hnegEvent
  obtain ⟨εq, hεq_pos, hεq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hnegMem
  refine ⟨min εq εdom, lt_min hεq_pos hεdom_pos, ?_⟩
  intro t ht
  -- Intersect the two right-neighborhood controls and finish with the quotient comparison lemma.
  have htq : q t < 0 := by
    exact hεq ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩
  have htdom : x + t • d ∈ effective_domain f := by
    exact hεdom t ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩
  refine ⟨htdom, ?_⟩
  exact lt_of_diffQuotient_neg (f := f) (x := x) (d := d) hfx_bot hfx_top ht.1 htq

end

namespace ERealFunction

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- A vector `y` is a descent direction of a `]-∞,+∞]`-valued function `f` at a point `x` of
its effective domain if there is a positive radius `ε` such that every step `x + α • y`
with `α ∈ ]0, ε]` strictly decreases the value of `f`. -/
@[expose] public def IsDescentDirectionAt (f : H → Set.Ioi (⊥ : EReal)) (x y : H) : Prop :=
  x ∈ effectiveDomain f ∧
    ∃ ε > (0 : ℝ), ∀ ⦃α : ℝ⦄, α ∈ Set.Ioc (0 : ℝ) ε →
      f.asEReal (x + α • y) < f.asEReal x

/-- Strict descent of `f` at `x` along `y` is equivalent to finiteness of `f x` and strict
decrease at all steps in a short positive interval that includes its upper endpoint. -/
public theorem isDescentDirectionAt_iff {f : H → Set.Ioi (⊥ : EReal)} {x y : H} :
    IsDescentDirectionAt f x y ↔
      x ∈ effectiveDomain f ∧
        ∃ ε > (0 : ℝ), ∀ ⦃α : ℝ⦄, α ∈ Set.Ioc (0 : ℝ) ε →
          f.asEReal (x + α • y) < f.asEReal x :=
  Iff.rfl

end ERealFunction
