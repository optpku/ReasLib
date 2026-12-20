/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FiniteDomain
public import ReasLib.Analysis.Convex.Lipschitz
public import Mathlib.Analysis.Calculus.Rademacher
public import ReasLib.Analysis.Calculus.DirectionalDerivative
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.EReal.Operations

/-!
# Directional derivatives of extended-real convex functions

At a point in the interior of the finite domain, every right directional
derivative is finite and the resulting function of the direction is
sublinear. The directional derivative also bounds the change in the
objective from below along a feasible displacement.

If the derivatives are evaluations of a continuous linear functional,
the real representative of the objective has the associated two-sided
line derivatives. In finite dimensions it has that functional as its
Fréchet derivative.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
-/

@[expose] public section

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex extended-real-valued function has a finite real directional derivative in every
direction at each interior point of its finite domain. -/
theorem exists_real_has_directional_derivative_at_of_convex_interior_point
    (f : E → EReal) (x d : E) (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    ∃ ℓ : ℝ, has_directional_derivative_at f x d ℓ := by
  have hNeBot : ∀ y : E, f y ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain f x hconvex hx
  have hxEff : x ∈ interior (effective_domain f) := by
    -- The no-`⊥` hypothesis identifies the finite and effective domains around `x`.
    simpa [finite_domain_eq_effective_domain hNeBot] using hx
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x + d)
  let g : ℝ → ℝ := fun t ↦ (f (line t)).toReal
  let S : Set ℝ := {t : ℝ | line t ∈ effective_domain f}
  have hconvReal :
      ConvexOn ℝ (effective_domain f) (fun y ↦ (f y).toReal) :=
    convexOn_toReal_of_is_convex_function hconvex (fun y _ ↦ hNeBot y)
  have hconvLine : ConvexOn ℝ S g := by
    -- Restrict the ambient convex function to the affine line through `x` in direction `d`.
    simpa [g, S] using! hconvReal.comp_affineMap line
  have hzeroInterior : (0 : ℝ) ∈ interior S := by
    -- Pull the interior membership of `x` back to the parameter value `t = 0`.
    have hzeroPre : (0 : ℝ) ∈ line ⁻¹' interior (effective_domain f) := by
      simpa [line, Set.preimage, AffineMap.lineMap_apply_zero] using hxEff
    have : (0 : ℝ) ∈ interior (line ⁻¹' effective_domain f) :=
      (preimage_interior_subset_interior_preimage AffineMap.lineMap_continuous) hzeroPre
    simpa [S, Set.preimage] using this
  have hderiv :
      HasDerivWithinAt g (derivWithin g (Set.Ioi 0) 0) (Set.Ioi 0) 0 :=
    hconvLine.hasDerivWithinAt_rightDeriv_of_mem_interior hzeroInterior
  refine ⟨derivWithin g (Set.Ioi 0) 0, ?_⟩
  -- Rewrite the one-variable derivative back into the chapter directional derivative predicate.
  have hderivLine :
      HasDerivWithinAt (fun t : ℝ ↦ (f (x + t • d)).toReal)
        (derivWithin g (Set.Ioi 0) 0) (Set.Ioi 0) 0 := by
    simpa [g, line, AffineMap.lineMap_apply_module', add_comm] using hderiv
  exact hasDirectionalDerivativeAtOfHasDerivWithinAtIoi f x d hx hderivLine

/-- A proper convex extended-real-valued function has a finite real directional derivative in
every direction at each interior point of its effective domain. -/
theorem exists_real_has_directional_derivative_at_of_proper_convex
    (f : E → EReal) (x d : E) [IsProperExtendedRealFunction f] (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    ∃ ℓ : ℝ, has_directional_derivative_at f x d ℓ := by
  let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  have hxFinite : x ∈ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  exact exists_real_has_directional_derivative_at_of_convex_interior_point f x d hconvex hxFinite

/-- At an interior point of the finite domain of a convex extended-real-valued function,
the directional derivative toward any point of the effective domain gives an affine lower bound. -/
theorem value_ge_value_add_directional_derivative_at_interior_finite_domain
    (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) (hy : y ∈ effective_domain f) :
    f y ≥ f x + directional_derivative f x (y - x) := by
  have hneBot : ∀ z : E, f z ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain f x hconvex hx
  have hxfd : x ∈ finite_domain f := interior_subset hx
  have hxeff : x ∈ interior (effective_domain f) := by
    -- The no-`⊥` helper identifies the finite and effective domains near `x`.
    simpa [finite_domain_eq_effective_domain hneBot] using hx
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let g : ℝ → ℝ := fun t ↦ (f (line t)).toReal
  let S : Set ℝ := {t : ℝ | line t ∈ effective_domain f}
  have hconvReal :
      ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    convexOn_toReal_of_is_convex_function hconvex (fun z _ ↦ hneBot z)
  have hconvLine : ConvexOn ℝ S g := by
    -- Restrict the convex finite-valued function to the line segment from `x` to `y`.
    simpa [g, S] using! hconvReal.comp_affineMap line
  have hzeroInterior : (0 : ℝ) ∈ interior S := by
    -- Pull the interior membership of `x` back along the affine line map.
    have hzeroPre : (0 : ℝ) ∈ line ⁻¹' interior (effective_domain f) := by
      simpa [line, Set.preimage, AffineMap.lineMap_apply_zero] using hxeff
    have : (0 : ℝ) ∈ interior (line ⁻¹' effective_domain f) :=
      (preimage_interior_subset_interior_preimage AffineMap.lineMap_continuous) hzeroPre
    simpa [S, Set.preimage] using this
  have hone : (1 : ℝ) ∈ S := by
    -- The endpoint `t = 1` of the line segment is exactly `y`.
    simpa [S, line] using hy
  have hderiv :
      HasDerivWithinAt g (derivWithin g (Set.Ioi 0) 0) (Set.Ioi 0) 0 :=
    hconvLine.hasDerivWithinAt_rightDeriv_of_mem_interior hzeroInterior
  have hdirHas :
      has_directional_derivative_at f x (y - x)
        ((derivWithin g (Set.Ioi 0) 0 : ℝ) : EReal) := by
    -- Convert the right derivative of the real line restriction back to the chapter definition.
    have hderivLine :
        HasDerivWithinAt (fun t : ℝ ↦ (f (x + t • (y - x))).toReal)
          (derivWithin g (Set.Ioi 0) 0) (Set.Ioi 0) 0 := by
      simpa [g, line, AffineMap.lineMap_apply_module', add_comm] using hderiv
    exact hasDirectionalDerivativeAtOfHasDerivWithinAtIoi
      f x (y - x) hx hderivLine
  have hboundReal :
      derivWithin g (Set.Ioi 0) 0 ≤ (f y).toReal - (f x).toReal := by
    -- The right derivative of a convex real function is bounded by the secant slope to `t = 1`.
    simpa [g, line, slope_def_field] using
      hconvLine.rightDeriv_le_slope_of_mem_interior hzeroInterior hone zero_lt_one
  have hyTop : f y ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hy)
  have hxTop : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hxfd.1)
  have hdirLeSub :
      directional_derivative f x (y - x) ≤ f y - f x := by
    -- Rewrite the real secant bound in `EReal` coordinates.
    calc
      directional_derivative f x (y - x) =
          ((derivWithin g (Set.Ioi 0) 0 : ℝ) : EReal) :=
        directional_derivative_eq_of_has_directional_derivative_at hdirHas
      _ ≤ (((f y).toReal - (f x).toReal : ℝ) : EReal) := EReal.coe_le_coe hboundReal
      _ = f y - f x := by
        rw [EReal.coe_sub, EReal.coe_toReal hyTop (hneBot y), EReal.coe_toReal hxTop hxfd.2]
  have hadd :
      directional_derivative f x (y - x) + f x ≤ f y :=
    (EReal.le_sub_iff_add_le (Or.inl hxfd.2) (Or.inr hyTop)).1 hdirLeSub
  simpa [add_comm] using hadd

/-- If a convex extended-real-valued function never takes the value `⊥`, its directional
derivative at an interior point of the effective domain gives an affine lower bound there. -/
theorem value_ge_value_add_directional_derivative_of_mem_effective_domain
    (f : E → EReal) (x y : E) (hconvex : is_convex_function f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) (hx : x ∈ interior (effective_domain f))
    (hy : y ∈ effective_domain f) :
    f y ≥ f x + directional_derivative f x (y - x) := by
  simpa [finite_domain_eq_effective_domain h_ne_bot] using
    value_ge_value_add_directional_derivative_at_interior_finite_domain f x y hconvex
      (by simpa [finite_domain_eq_effective_domain h_ne_bot] using hx) hy


variable (f : E → EReal) (x : E)

/-- The directional derivative of a convex extended-real-valued function at an interior point
of its finite domain is a proper extended-real-valued function of the direction. -/
theorem directionalDerivativeIsProperExtendedRealFunction
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    IsProperExtendedRealFunction (directional_derivative f x) := by
  refine ⟨?_, ?_⟩
  · intro d
    -- The existence theorem supplies a real representative for each directional derivative.
    rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      (f := f) (x := x) (d := d) hconvex hx with ⟨ℓ, hℓ⟩
    rw [directional_derivative_eq_of_has_directional_derivative_at hℓ]
    exact EReal.coe_ne_bot _
  · rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      (f := f) (x := x) (d := (0 : E)) hconvex hx with ⟨ℓ, hℓ⟩
    refine ⟨0, ?_⟩
    change directional_derivative f x (0 : E) < ⊤
    rw [directional_derivative_eq_of_has_directional_derivative_at hℓ]
    exact EReal.coe_lt_top _

/-- The directional derivative of a convex extended-real-valued function at an interior point
of its finite domain satisfies the segment inequality in the direction variable. -/
lemma directionalDerivativeSegmentIneq
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {d₁ d₂ : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    directional_derivative f x (t • d₁ + (1 - t) • d₂) ≤
      (t : EReal) * directional_derivative f x d₁ + (1 - t : EReal) * directional_derivative f x d₂ := by
  let d : E := t • d₁ + (1 - t) • d₂
  let q : E → ℝ → ℝ :=
    fun v α ↦ ((f (x + α • v)).toReal - (f x).toReal) / α
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
    (f := f) (x := x) (d := d) hconvex hx with ⟨ℓ, hℓ⟩
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
    (f := f) (x := x) (d := d₁) hconvex hx with ⟨ℓ₁, hℓ₁⟩
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
    (f := f) (x := x) (d := d₂) hconvex hx with ⟨ℓ₂, hℓ₂⟩
  have hq : Tendsto (q d) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) :=
    tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f := f) (x := x) hx hℓ
  have hq₁ : Tendsto (q d₁) (𝓝[>] (0 : ℝ)) (𝓝 ℓ₁) :=
    tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f := f) (x := x) hx hℓ₁
  have hq₂ : Tendsto (q d₂) (𝓝[>] (0 : ℝ)) (𝓝 ℓ₂) :=
    tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f := f) (x := x) hx hℓ₂
  have hxfd : x ∈ finite_domain f := interior_subset hx
  have hpos : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
  have hpointwise :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), q d α ≤ t * q d₁ α + (1 - t) * q d₂ α := by
    filter_upwards
      [eventuallyMemFiniteDomainAlong (f := f) (x := x) hx d,
        eventuallyMemFiniteDomainAlong (f := f) (x := x) hx d₁,
        eventuallyMemFiniteDomainAlong (f := f) (x := x) hx d₂, hpos] with α hd hd₁ hd₂ hα
    have hrewrite :
        t • x + t • α • d₁ + ((1 - t) • x + (1 - t) • α • d₂) = x + α • d := by
      -- Expand both sides into the same affine normal form.
      dsimp [d]
      have hsum : t + (1 - t) = 1 := by linarith
      calc
        t • x + t • α • d₁ + ((1 - t) • x + (1 - t) • α • d₂)
            = (t • x + (1 - t) • x) + ((α * t) • d₁ + (α * (1 - t)) • d₂) := by
                rw [smul_smul, smul_smul]
                rw [mul_comm t α, mul_comm (1 - t) α]
                abel
        _ = x + ((α * t) • d₁ + (α * (1 - t)) • d₂) := by
              rw [← add_smul, hsum, one_smul]
        _ = x + (α * t) • d₁ + (α * (1 - t)) • d₂ := by
              abel
        _ = x + α • (t • d₁ + (1 - t) • d₂) := by
              rw [smul_add, smul_smul, smul_smul]
              rw [mul_comm α t, mul_comm α (1 - t)]
              abel
    have hseg :
        f (x + α • d) ≤
          (t : EReal) * f (x + α • d₁) + (1 - t : EReal) * f (x + α • d₂) := by
      -- Apply convexity to the two nearby finite points along the chosen rays.
      simpa [hrewrite] using
        @is_convex_function.segment_ineq E _ _ f
          (properExtendedRealFunctionOfConvexInteriorFiniteDomain (f := f) (x := x) hconvex hx) hconvex _ _ hd₁.1 hd₂.1 _ ht
    have hsegReal :
        (f (x + α • d)).toReal ≤
          t * (f (x + α • d₁)).toReal + (1 - t) * (f (x + α • d₂)).toReal := by
      exact EReal.coe_le_coe_iff.mp <| by
        simpa [EReal.coe_mul, EReal.coe_add,
          EReal.coe_toReal (mem_effective_domain.mp hd.1).ne hd.2,
          EReal.coe_toReal (mem_effective_domain.mp hd₁.1).ne hd₁.2,
          EReal.coe_toReal (mem_effective_domain.mp hd₂.1).ne hd₂.2] using hseg
    have hsub :
        (f (x + α • d)).toReal - (f x).toReal ≤
          t * ((f (x + α • d₁)).toReal - (f x).toReal) +
            (1 - t) * ((f (x + α • d₂)).toReal - (f x).toReal) := by
      -- Subtract the common base value `f x` from the segment inequality.
      nlinarith [hsegReal]
    have hdiv :
        ((f (x + α • d)).toReal - (f x).toReal) / α ≤
          (t * ((f (x + α • d₁)).toReal - (f x).toReal) +
              (1 - t) * ((f (x + α • d₂)).toReal - (f x).toReal)) / α := by
      exact div_le_div_of_nonneg_right hsub (le_of_lt hα)
    have hsplit :
        (t * ((f (x + α • d₁)).toReal - (f x).toReal) +
            (1 - t) * ((f (x + α • d₂)).toReal - (f x).toReal)) / α =
          t * q d₁ α + (1 - t) * q d₂ α := by
      dsimp [q]
      field_simp [ne_of_gt hα]
    simpa [q, hsplit] using hdiv
  have hright :
      Tendsto (fun α : ℝ ↦ t * q d₁ α + (1 - t) * q d₂ α)
        (𝓝[>] (0 : ℝ))
        (𝓝 (t * ℓ₁ + (1 - t) * ℓ₂)) := by
    -- The right-hand side is a continuous real combination of the two quotient limits.
    exact (tendsto_const_nhds.mul hq₁).add ((tendsto_const_nhds.mul hq₂))
  have hlim :
      ℓ ≤ t * ℓ₁ + (1 - t) * ℓ₂ :=
    le_of_tendsto_of_tendsto hq hright hpointwise
  -- Convert the real limit inequality back to the totalized directional derivative values.
  calc
    directional_derivative f x d = (ℓ : EReal) := directional_derivative_eq_of_has_directional_derivative_at hℓ
    _ ≤ ((t * ℓ₁ + (1 - t) * ℓ₂ : ℝ) : EReal) := EReal.coe_le_coe hlim
    _ = (((t * ℓ₁ : ℝ) : EReal) + (((1 - t) * ℓ₂ : ℝ) : EReal)) := by
      rw [EReal.coe_add]
    _ = (t : EReal) * (ℓ₁ : EReal) + (((1 - t : ℝ) : EReal) * (ℓ₂ : EReal)) := by
      rw [EReal.coe_mul, EReal.coe_mul]
    _ = (t : EReal) * (ℓ₁ : EReal) + (1 - t : EReal) * (ℓ₂ : EReal) := by
      rfl
    _ = (t : EReal) * directional_derivative f x d₁ + (1 - t : EReal) * directional_derivative f x d₂ := by
      rw [directional_derivative_eq_of_has_directional_derivative_at hℓ₁,
        directional_derivative_eq_of_has_directional_derivative_at hℓ₂]

/-- The directional derivative of a convex extended-real-valued function at an interior point
of its finite domain is convex as a function of the direction. -/
theorem directional_derivative_is_convex_function
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    is_convex_function (directional_derivative f x) := by
  apply (@is_convex_function_iff_segment_ineq E _ _ (directional_derivative f x)
    (directionalDerivativeIsProperExtendedRealFunction (f := f) (x := x) hconvex hx)).mpr
  intro d₁ _ d₂ _ t ht
  -- The local segment inequality proved above is exactly the convexity API endpoint.
  exact directionalDerivativeSegmentIneq (f := f) (x := x) hconvex hx ht

/-- The directional derivative of a convex extended-real-valued function at an interior point
of its finite domain is positively homogeneous in the direction. -/
theorem directional_derivative_nonneg_smul
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    (a : ℝ) (ha : 0 ≤ a) (d : E) :
    directional_derivative f x (a • d) = (a : EReal) * directional_derivative f x d := by
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
    (f := f) (x := x) (d := d) hconvex hx with ⟨ℓ, hℓ⟩
  have hscaled :
      has_directional_derivative_at f x (a • d) ((a * ℓ : ℝ) : EReal) :=
    hasDirectionalDerivativeAtNonnegSmul (f := f) (x := x) hx ha hℓ
  -- Identify both directional derivatives with the real witnesses given by the existence theorem.
  calc
    directional_derivative f x (a • d) = ((a * ℓ : ℝ) : EReal) :=
      directional_derivative_eq_of_has_directional_derivative_at hscaled
    _ = (a : EReal) * directional_derivative f x d := by
      rw [directional_derivative_eq_of_has_directional_derivative_at hℓ, EReal.coe_mul]

end


section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior effective-domain point of a proper convex function, every directional
derivative equals the coercion of its real representative. -/
lemma directionalDerivative_eq_coe_toReal_at_interior_point
    {f : E → EReal} [IsProperExtendedRealFunction f] {x v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    directional_derivative f x v = ((directional_derivative f x v).toReal : EReal) := by
  let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  have hxFinite : x ∈ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  -- The Chapter 3 existence theorem identifies the directional derivative with a finite real limit.
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      f x v hconvex hxFinite with
    ⟨ℓ, hℓ⟩
  rw [directional_derivative_eq_of_has_directional_derivative_at hℓ]
  simp

/-- The real representative of the directional derivative of a proper convex function is
subadditive at each interior point of its effective domain. -/
lemma directionalDerivativeToReal_add_le_at_interior_point
    {f : E → EReal} [IsProperExtendedRealFunction f] {x u v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    (directional_derivative f x (u + v)).toReal ≤
      (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  have hxFinite : x ∈ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  have hconv_toReal :
      ConvexOn ℝ (effective_domain (directional_derivative f x))
        (fun w : E ↦ (directional_derivative f x w).toReal) :=
    convexOn_toReal_of_is_convex_function
      (directional_derivative_is_convex_function f x hconvex hxFinite)
      (fun w _ ↦ by
        rw [directionalDerivative_eq_coe_toReal_at_interior_point hconvex hx]
        exact EReal.coe_ne_bot _)
  have hu_dom : u ∈ effective_domain (directional_derivative f x) := by
    refine mem_effective_domain.mpr ?_
    rw [directionalDerivative_eq_coe_toReal_at_interior_point hconvex hx]
    exact EReal.coe_lt_top _
  have hv_dom : v ∈ effective_domain (directional_derivative f x) := by
    refine mem_effective_domain.mpr ?_
    rw [directionalDerivative_eq_coe_toReal_at_interior_point hconvex hx]
    exact EReal.coe_lt_top _
  have hmid :
      (directional_derivative f x ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)).toReal ≤
        (1 / 2 : ℝ) * (directional_derivative f x u).toReal +
          (1 / 2 : ℝ) * (directional_derivative f x v).toReal := by
    simpa using
      hconv_toReal.2 hu_dom hv_dom (by norm_num) (by norm_num) (by ring)
  have hscale :
      (directional_derivative f x (u + v)).toReal =
        2 * (directional_derivative f x ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)).toReal := by
    simpa [smul_add, smul_smul, EReal.toReal_mul, add_comm, add_left_comm, add_assoc] using
      congrArg EReal.toReal
        (directional_derivative_nonneg_smul
          f x hconvex hxFinite 2 (by norm_num) ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))
  linarith

/-- At an interior effective-domain point of a proper convex function, the real representative
of its directional derivative is positively homogeneous and subadditive. -/
lemma directionalDerivativeToRealSublinear
    {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    (∀ a : ℝ, 0 < a → ∀ v : E,
        (directional_derivative f x (a • v)).toReal =
          a * (directional_derivative f x v).toReal) ∧
      ∀ u v : E,
        (directional_derivative f x (u + v)).toReal ≤
          (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  have hxFinite : x ∈ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  refine ⟨?_, ?_⟩
  · intro a ha v
    -- Read the `EReal` homogeneity theorem through `toReal`.
    simpa [EReal.toReal_mul] using
      congrArg EReal.toReal
        (directional_derivative_nonneg_smul f x hconvex hxFinite a ha.le v)
  · intro u v
    exact directionalDerivativeToReal_add_le_at_interior_point hconvex hx

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a common interior finite-domain point of two convex functions, the real representative
of the directional derivative of their sum is bounded by the sum of the real representatives. -/
lemma directionalDerivativeToReal_add_le_of_memInteriors
    {f₁ f₂ : E → EReal} {x d : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    (directional_derivative (f₁ + f₂) x d).toReal ≤
      (directional_derivative f₁ x d).toReal + (directional_derivative f₂ x d).toReal := by
  have hne₁ : ∀ y, f₁ y ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain f₁ x hconvex₁ hx₁
  have hne₂ : ∀ y, f₂ y ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain f₂ x hconvex₂ hx₂
  have hsumConvex : is_convex_function (f₁ + f₂) := by
    exact is_convex_function_pointwise_add hconvex₁ hconvex₂ hne₁ hne₂
  have hxSum : x ∈ interior (finite_domain (f₁ + f₂)) :=
    memInterior_finiteDomain_add_of_memInteriors hconvex₁ hconvex₂ hx₁ hx₂
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      (f₁ + f₂) x d hsumConvex hxSum with
    ⟨ℓsum, hℓsum⟩
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      f₁ x d hconvex₁ hx₁ with
    ⟨ℓ₁, hℓ₁⟩
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      f₂ x d hconvex₂ hx₂ with
    ⟨ℓ₂, hℓ₂⟩
  let qsum : ℝ → ℝ := fun α ↦
    (((f₁ + f₂) (x + α • d)).toReal - ((f₁ + f₂) x).toReal) / α
  let q₁ : ℝ → ℝ := fun α ↦
    ((f₁ (x + α • d)).toReal - (f₁ x).toReal) / α
  let q₂ : ℝ → ℝ := fun α ↦
    ((f₂ (x + α • d)).toReal - (f₂ x).toReal) / α
  have hqsum : Tendsto qsum (𝓝[>] (0 : ℝ)) (𝓝 ℓsum) :=
    tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f₁ + f₂) x hxSum hℓsum
  have hq₁ : Tendsto q₁ (𝓝[>] (0 : ℝ)) (𝓝 ℓ₁) :=
    tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt f₁ x hx₁ hℓ₁
  have hq₂ : Tendsto q₂ (𝓝[>] (0 : ℝ)) (𝓝 ℓ₂) :=
    tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt f₂ x hx₂ hℓ₂
  have hxfd₁ : x ∈ finite_domain f₁ := interior_subset hx₁
  have hxfd₂ : x ∈ finite_domain f₂ := interior_subset hx₂
  have hpos : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
  have hrewrite :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), qsum α = q₁ α + q₂ α := by
    filter_upwards
      [eventuallyMemFiniteDomainAlong f₁ x hx₁ d, eventuallyMemFiniteDomainAlong f₂ x hx₂ d,
        hpos] with α hα₁ hα₂ hα
    have hαne : α ≠ 0 := ne_of_gt hα
    have hx₁_top : f₁ x ≠ ⊤ := (mem_effective_domain.mp hxfd₁.1).ne
    have hx₂_top : f₂ x ≠ ⊤ := (mem_effective_domain.mp hxfd₂.1).ne
    have hα₁_top : f₁ (x + α • d) ≠ ⊤ := (mem_effective_domain.mp hα₁.1).ne
    have hα₂_top : f₂ (x + α • d) ≠ ⊤ := (mem_effective_domain.mp hα₂.1).ne
    have hsum_alpha :
        ((f₁ + f₂) (x + α • d)).toReal =
          (f₁ (x + α • d)).toReal + (f₂ (x + α • d)).toReal := by
      rw [Pi.add_apply, EReal.toReal_add hα₁_top hα₁.2 hα₂_top hα₂.2]
    have hsum_x :
        ((f₁ + f₂) x).toReal = (f₁ x).toReal + (f₂ x).toReal := by
      rw [Pi.add_apply, EReal.toReal_add hx₁_top hxfd₁.2 hx₂_top hxfd₂.2]
    -- After converting the finite sum values to real arithmetic, the quotient splits termwise.
    dsimp [qsum, q₁, q₂]
    rw [EReal.toReal_add hα₁_top hα₁.2 hα₂_top hα₂.2,
      EReal.toReal_add hx₁_top hxfd₁.2 hx₂_top hxfd₂.2]
    field_simp [hαne]
    ring
  have hqadd_to_sum : Tendsto (fun α : ℝ ↦ q₁ α + q₂ α) (𝓝[>] (0 : ℝ)) (𝓝 (ℓ₁ + ℓ₂)) :=
    hq₁.add hq₂
  have hqadd_to_lsum : Tendsto (fun α : ℝ ↦ q₁ α + q₂ α) (𝓝[>] (0 : ℝ)) (𝓝 ℓsum) := by
    exact hqsum.congr' hrewrite
  have hlim : ℓsum = ℓ₁ + ℓ₂ := tendsto_nhds_unique hqadd_to_lsum hqadd_to_sum
  -- Rewrite each directional derivative through its finite real witness and conclude.
  rw [directional_derivative_eq_of_has_directional_derivative_at hℓsum,
    directional_derivative_eq_of_has_directional_derivative_at hℓ₁,
    directional_derivative_eq_of_has_directional_derivative_at hℓ₂]
  simpa using le_of_eq hlim

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior point of the finite domain of a convex function, every directional
derivative is finite and equals the coercion of its real representative. -/
lemma directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain
    {f : E → EReal} {x v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    directional_derivative f x v = ((directional_derivative f x v).toReal : EReal) := by
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      (f := f) (x := x) (d := v) hconvex hx with
    ⟨ℓ, hℓ⟩
  -- The directional derivative is represented by the finite real witness from Theorem 3.8.
  rw [directional_derivative_eq_of_has_directional_derivative_at hℓ]
  simp

/-- At an interior point of the finite domain of a convex function, the real representative
of the directional derivative is subadditive in the direction. -/
lemma directionalDerivativeToReal_add_le_at_interior_finiteDomain
    {f : E → EReal} {x u v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    (directional_derivative f x (u + v)).toReal ≤
      (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  have hproperDerivative : IsProperExtendedRealFunction (directional_derivative f x) :=
    directionalDerivativeIsProperExtendedRealFunction (f := f) (x := x) hconvex hx
  have hconv_toReal :
      ConvexOn ℝ (effective_domain (directional_derivative f x))
        (fun w : E ↦ (directional_derivative f x w).toReal) :=
    convexOn_toReal_of_is_convex_function
      (directional_derivative_is_convex_function (f := f) (x := x) hconvex hx)
      (fun w _ ↦ hproperDerivative.ne_bot w)
  have hu_dom : u ∈ effective_domain (directional_derivative f x) := by
    refine mem_effective_domain.mpr ?_
    rw [directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain
      (f := f) (x := x) (v := u) hconvex hx]
    exact EReal.coe_lt_top _
  have hv_dom : v ∈ effective_domain (directional_derivative f x) := by
    refine mem_effective_domain.mpr ?_
    rw [directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain
      (f := f) (x := x) (v := v) hconvex hx]
    exact EReal.coe_lt_top _
  have hmid :
      (directional_derivative f x ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)).toReal ≤
        (1 / 2 : ℝ) * (directional_derivative f x u).toReal +
          (1 / 2 : ℝ) * (directional_derivative f x v).toReal := by
    simpa using
      hconv_toReal.2 hu_dom hv_dom (by norm_num) (by norm_num) (by ring)
  have hscale :
      (directional_derivative f x (u + v)).toReal =
        2 * (directional_derivative f x ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)).toReal := by
    -- Positive homogeneity reduces the full sum to the midpoint combination.
    simpa [smul_add, smul_smul, EReal.toReal_mul, add_comm, add_left_comm, add_assoc] using
      congrArg EReal.toReal
        (directional_derivative_nonneg_smul
          (f := f) (x := x) hconvex hx 2 (by norm_num)
          ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))
  linarith

/-- At an interior point of the finite domain of a convex function, the real representative
of the directional derivative is positively homogeneous and subadditive. -/
lemma directionalDerivativeToRealSublinear_of_memInterior_finiteDomain
    {f : E → EReal} {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    (∀ a : ℝ, 0 < a → ∀ v : E,
        (directional_derivative f x (a • v)).toReal =
          a * (directional_derivative f x v).toReal) ∧
      ∀ u v : E,
        (directional_derivative f x (u + v)).toReal ≤
          (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  refine ⟨?_, ?_⟩
  · intro a ha v
    -- Positive homogeneity is inherited directly from the owner directional derivative.
    simpa [EReal.toReal_mul] using
      congrArg EReal.toReal
        (directional_derivative_nonneg_smul (f := f) (x := x) hconvex hx a ha.le v)
  · intro u v
    exact directionalDerivativeToReal_add_le_at_interior_finiteDomain
      (f := f) (x := x) (u := u) (v := v) hconvex hx

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If all directional derivatives of a convex extended-real-valued function at an interior
finite-domain point are evaluations of a continuous linear functional, its real representative
has the corresponding line derivative in every direction. -/
lemma hasLineDerivAt_toReal_of_directionalDerivativeEq_apply
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) {g : StrongDual ℝ E}
    (hdir : ∀ d : E, directional_derivative f x d = (g d : EReal)) (v : E) :
    HasLineDerivAt ℝ (fun y ↦ (f y).toReal) (g v) x v := by
  have hdir_v : ∃ ℓv : ℝ, has_directional_derivative_at f x v ℓv :=
    exists_real_has_directional_derivative_at_of_convex_interior_point
      (f := f) (x := x) (d := v) hconvex hx
  rcases hdir_v with ⟨ℓv, hℓv_raw⟩
  have hℓv_eq : ℓv = g v := by
    exact_mod_cast
      (calc
      ((ℓv : ℝ) : EReal) = directional_derivative f x v := by
        symm
        exact directional_derivative_eq_of_has_directional_derivative_at hℓv_raw
      _ = (g v : EReal) := hdir v)
  have hℓv : has_directional_derivative_at f x v ((g v : ℝ) : EReal) := by
    simpa [hℓv_eq] using hℓv_raw
  have hright :
      Filter.Tendsto (fun t : ℝ ↦ ((f (x + t • v)).toReal - (f x).toReal) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (g v)) := by
    have hquotient :
        ∀ {d : E} {ℓ : ℝ},
          has_directional_derivative_at f x d (ℓ : EReal) →
            Tendsto (fun t : ℝ ↦ ((f (x + t • d)).toReal - (f x).toReal) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 ℓ) :=
      tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f := f) (x := x) hx
    exact hquotient hℓv
  have hdir_neg : ∃ ℓneg : ℝ, has_directional_derivative_at f x (-v) ℓneg :=
    exists_real_has_directional_derivative_at_of_convex_interior_point
      (f := f) (x := x) (d := (-v)) hconvex hx
  rcases hdir_neg with ⟨ℓneg, hℓneg_raw⟩
  have hℓneg_eq : ℓneg = g (-v) := by
    exact_mod_cast
      (calc
      ((ℓneg : ℝ) : EReal) = directional_derivative f x (-v) := by
        symm
        exact directional_derivative_eq_of_has_directional_derivative_at hℓneg_raw
      _ = (g (-v) : EReal) := hdir (-v))
  have hℓneg : has_directional_derivative_at f x (-v) ((g (-v) : ℝ) : EReal) := by
    simpa [hℓneg_eq] using hℓneg_raw
  have hneg_right :
      Filter.Tendsto (fun t : ℝ ↦ ((f (x + t • (-v))).toReal - (f x).toReal) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (g (-v))) := by
    have hquotient :
        ∀ {d : E} {ℓ : ℝ},
          has_directional_derivative_at f x d (ℓ : EReal) →
            Tendsto (fun t : ℝ ↦ ((f (x + t • d)).toReal - (f x).toReal) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 ℓ) :=
      tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f := f) (x := x) hx
    exact hquotient hℓneg
  have hleft_aux :
      Filter.Tendsto (fun t : ℝ ↦ ((f (x + (-t) • v)).toReal - (f x).toReal) / (-t))
        (𝓝[>] (0 : ℝ)) (𝓝 (g v)) := by
    -- The left quotient in direction `v` is the negative of the right quotient in direction `-v`.
    refine (show Tendsto (fun t : ℝ ↦ -(((f (x + t • (-v))).toReal - (f x).toReal) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 (g v)) from ?_).congr' ?_
    · simpa using hneg_right.neg
    · filter_upwards with t
      simp [div_eq_mul_inv, mul_comm]
  have hleft :
      Filter.Tendsto (fun t : ℝ ↦ ((f (x + t • v)).toReal - (f x).toReal) / t)
        (𝓝[<] (0 : ℝ)) (𝓝 (g v)) := by
    -- Transfer the positive-direction estimate for `-v` through `t ↦ -t`.
    refine (hleft_aux.comp
      (show Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) by
        have hneg_tendsto :
            Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] (-(0 : ℝ))) :=
          tendsto_neg_nhdsLT
        simpa using hneg_tendsto)).congr' ?_
    filter_upwards with t
    simp
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ (f (x + t • v)).toReal) (g v) (0 : ℝ) := by
    -- The left and right slope limits agree, so the one-dimensional derivative exists.
    let lineFun : ℝ → ℝ := fun t ↦ (f (x + t • v)).toReal
    have hleft_slope :
        Tendsto (slope lineFun 0) (𝓝[<] (0 : ℝ)) (𝓝 (g v)) := by
      rw [show slope lineFun 0 = fun t : ℝ ↦ (lineFun t - lineFun 0) / (t - 0) by
        funext t
        rw [slope_def_field]]
      simpa [lineFun] using hleft
    have hright_slope :
        Tendsto (slope lineFun 0) (𝓝[>] (0 : ℝ)) (𝓝 (g v)) := by
      rw [show slope lineFun 0 = fun t : ℝ ↦ (lineFun t - lineFun 0) / (t - 0) by
        funext t
        rw [slope_def_field]]
      simpa [lineFun] using hright
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    exact ⟨hleft_slope, hright_slope⟩
  simpa [HasLineDerivAt] using hderiv

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, a convex extended-real-valued function whose
directional derivatives at an interior finite-domain point are given by a continuous linear
functional has that functional as the Fréchet derivative of its real representative. -/
lemma hasFDerivAt_toReal_of_directionalDerivativeEq_apply
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) {g : StrongDual ℝ E}
    (hdir : ∀ d : E, directional_derivative f x d = (g d : EReal)) :
    HasFDerivAt (fun y ↦ (f y).toReal) g x := by
  have h_ne_bot : ∀ y : E, f y ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain (f := f) (x := x) hconvex hx
  have hx_effective : x ∈ interior (effective_domain f) :=
    interior_mono (fun _ hy ↦ hy.1) hx
  obtain ⟨ε, hε_pos, L, hclosed_subset, hLip⟩ :=
    exists_closedBall_lipschitzOnWith_toReal_of_mem_interior f x hconvex
      (fun y _ ↦ h_ne_bot y) hx_effective
  obtain ⟨F, hF_lip, hF_eqOn⟩ := hLip.extend_real
  have hEqNhds : F =ᶠ[𝓝 x] fun y ↦ (f y).toReal := by
    -- The Lipschitz extension agrees with the original real-valued restriction on a neighborhood.
    filter_upwards [Metric.closedBall_mem_nhds x hε_pos] with y hy
    exact (hF_eqOn hy).symm
  have hF_line : ∀ v : E, HasLineDerivAt ℝ F (g v) x v := by
    intro v
    exact (hEqNhds.hasLineDerivAt_iff).2
      (hasLineDerivAt_toReal_of_directionalDerivativeEq_apply f x hconvex hx hdir v)
  have hFderiv : HasFDerivAt F g x := by
    -- Rademacher's finite-dimensional reconstruction turns the line derivatives into a Fréchet derivative.
    have hs_univ : Metric.sphere (0 : E) 1 ⊆ closure (Set.univ : Set E) := by simp
    exact hF_lip.hasFDerivAt_of_hasLineDerivAt_of_closure
      hs_univ
      fun v _ ↦ hF_line v
  exact (hEqNhds.hasFDerivAt_iff).1 hFderiv

end

end
