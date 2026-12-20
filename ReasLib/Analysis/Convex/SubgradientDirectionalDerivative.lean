/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.DirectionalDerivative
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Subgradients and directional derivatives

At an interior point of the finite domain of a convex extended-real
function, algebraic subgradients are exactly the linear functionals
dominated by the directional derivative. For proper convex functions,
the Hahn–Banach theorem gives a dominated functional attaining the
derivative in any nonzero direction, and it yields subgradient existence
at interior points of the effective domain.

In finite dimensions, the directional derivative in each direction is
the maximum of the subgradient pairings in that direction.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior effective-domain point of a proper convex function, a dominated algebraic
linear functional attains the directional derivative in any nonzero direction. -/
lemma existsDominatedLinearFunctional_eqDirectionalDerivative
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) (hd : d ≠ 0) :
    ∃ g : Module.Dual ℝ E,
      (∀ v : E, g v ≤ (directional_derivative f x v).toReal) ∧
        ((g d : ℝ) : EReal) = directional_derivative f x d := by
  let N : E → ℝ := fun v ↦ (directional_derivative f x v).toReal
  obtain ⟨hN_hom, hN_add⟩ := directionalDerivativeToRealSublinear hconvex hx
  let fspan : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton d (N d) hd
  have hN_zero : N (0 : E) = 0 := by
    -- The zero-direction quotient is constantly zero.
    have hzero :
        directional_derivative f x (0 : E) = (0 : EReal) := by
      simpa using
        directional_derivative_nonneg_smul
          f x hconvex
          (by
            let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
            simpa [finite_domain_eq_effective_domain h_ne_bot] using hx)
          0 (by positivity) d
    simp [N, hzero]
  have hf_le : ∀ z : fspan.domain, fspan z ≤ N z := by
    intro z
    rcases Submodule.mem_span_singleton.mp z.2 with ⟨c, hc⟩
    have hspan : c • d ∈ fspan.domain := by
      simpa [fspan] using
        Submodule.smul_mem (ℝ ∙ d) c (Submodule.mem_span_singleton_self d)
    let ddom : fspan.domain := ⟨d, by simp [fspan]⟩
    have hz_subtype : z = ⟨c • d, hspan⟩ := by
      apply Subtype.ext
      exact hc.symm
    have happly : fspan ⟨c • d, hspan⟩ = c * N d := by
      calc
        fspan ⟨c • d, hspan⟩ = fspan (c • ddom) := by rfl
        _ = c • fspan ddom := by rw [LinearPMap.map_smul]
        _ = c * N d := by
          rw [LinearPMap.mkSpanSingleton_apply ℝ ℝ hd (N d)]
          simp [smul_eq_mul]
    by_cases hc_nonneg : 0 ≤ c
    · rcases eq_or_lt_of_le hc_nonneg with rfl | hc_pos
      · -- The zero multiple is the zero element of the span.
        have hEq : fspan z = N z := by
          rw [hz_subtype, happly]
          simp [hN_zero]
        exact hEq.le
      · -- Positive multiples are exactly the homogeneous branch of the sublinear majorant.
        have hEq : fspan z = N z := by
          calc
            fspan z = c * N d := by rw [hz_subtype]; exact happly
            _ = N (c • d) := by
              symm
              exact hN_hom c hc_pos d
            _ = N z := by simp [hc]
        exact hEq.le
    · have hc_neg : c < 0 := lt_of_not_ge hc_nonneg
      have hsub :
          N (0 : E) ≤ N (c • d) + N ((-c) • d) := by
        simpa using
          hN_add (c • d) ((-c) • d)
      have hneg_hom : N ((-c) • d) = (-c) * N d :=
        hN_hom (-c) (neg_pos.mpr hc_neg) d
      have hzero_le : 0 ≤ N (c • d) + (-c) * N d := by
        rw [hN_zero, hneg_hom] at hsub
        exact hsub
      have hle : c * N d ≤ N (c • d) := by
        linarith
      calc
        fspan z = c * N d := by rw [hz_subtype]; exact happly
        _ ≤ N (c • d) := hle
        _ = N z := by simp [hc]
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear fspan N hN_hom hN_add hf_le
  have hgd : g d = N d := by
    let ddom : fspan.domain := ⟨d, by simp [fspan]⟩
    have hgd' := hg_ext ddom
    rw [LinearPMap.mkSpanSingleton_apply ℝ ℝ hd (N d)] at hgd'
    simpa using hgd'
  refine ⟨g, hg_le, ?_⟩
  -- Rewrite the attained real value back to the `EReal` directional derivative.
  calc
    ((g d : ℝ) : EReal) = ((N d : ℝ) : EReal) := by
      simpa using congrArg (fun t : ℝ ↦ (t : EReal)) hgd
    _ = directional_derivative f x d := by
      simpa [N] using
        (directionalDerivative_eq_coe_toReal_at_interior_point hconvex hx).symm

/-- An algebraic linear functional dominated by the real representative of the directional
derivative of a proper convex function is a subgradient at each interior effective-domain point. -/
lemma dominatedLinearFunctional_memSubdifferential
    {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E}
    (hg_dom : ∀ v : E, g v ≤ (directional_derivative f x v).toReal) :
    g ∈ ∂f(x) := by
  let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  -- Rewrite subdifferential membership to the domain-restricted affine support inequality.
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨interior_subset hx, ?_⟩
  intro y hy
  have hpair :
      (g (y - x) : EReal) ≤ directional_derivative f x (y - x) := by
    rw [directionalDerivative_eq_coe_toReal_at_interior_point hconvex hx]
    exact EReal.coe_le_coe (hg_dom (y - x))
  have hsupport :
      f y ≥ f x + directional_derivative f x (y - x) :=
    value_ge_value_add_directional_derivative_of_mem_effective_domain
      f x y hconvex h_ne_bot hx hy
  -- Compare the dominated linear functional to the owner directional-derivative support bound.
  have hsum :
      f x + (g (y - x) : EReal) ≤ f x + directional_derivative f x (y - x) := by
    simpa [add_comm] using add_le_add_left hpair (f x)
  exact le_trans hsum (by simpa [ge_iff_le] using hsupport)

/-- Every subgradient pairing of a proper convex function is bounded above by its directional
derivative at an interior point of its effective domain. -/
lemma subgradientPairing_leDirectionalDerivative
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  have hxFinite : x ∈ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      f x d hconvex hxFinite with
    ⟨ℓ, hℓ⟩
  have hquot :
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((ℓ : ℝ) : EReal)) := hℓ
  have hdom :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • d ∈ effective_domain f := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using
      eventuallyMemFiniteDomainAlong f x hxFinite d
  have hpos :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hg
  have hpointwise :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        (g d : EReal) ≤ (f (x + α • d) - f x) / (α : EReal) := by
    filter_upwards [hdom, hpos] with α hαdom hαpos
    have hsub :
        f x + (((α * g d : ℝ) : EReal)) ≤ f (x + α • d) := by
      simpa [map_smul, smul_eq_mul, ge_iff_le, add_comm, add_left_comm, add_assoc] using
        hg.2 (x + α • d) hαdom
    have hx_top : f x ≠ ⊤ := (mem_effective_domain.mp (interior_subset hx)).ne
    have hmule :
        (((α * g d : ℝ) : EReal)) ≤ f (x + α • d) - f x := by
      exact
        (EReal.le_sub_iff_add_le (Or.inl (h_ne_bot x)) (Or.inl hx_top)).2
          (by simpa [add_comm] using hsub)
    have hαE_pos : (0 : EReal) < (α : EReal) := by
      exact_mod_cast hαpos
    have hdiv :
        (g d : EReal) ≤ (f (x + α • d) - f x) / (α : EReal) := by
      rw [EReal.le_div_iff_mul_le hαE_pos (EReal.coe_ne_top α)]
      simpa [EReal.coe_mul, mul_comm] using hmule
    exact hdiv
  have hle :
      (g d : EReal) ≤ ((ℓ : ℝ) : EReal) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hquot hpointwise
  calc
    (g d : EReal) ≤ ((ℓ : ℝ) : EReal) := hle
    _ = directional_derivative f x d := by
      symm
      exact directional_derivative_eq_of_has_directional_derivative_at hℓ

/-- An algebraic linear functional dominated by the real representative of the directional
derivative of a convex function is a subgradient at an interior finite-domain point. -/
lemma dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain
    {f : E → EReal} {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ E}
    (hg_dom : ∀ v : E, g v ≤ (directional_derivative f x v).toReal) :
    g ∈ ∂ f(x) := by
  have hproper : IsProperExtendedRealFunction f :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain
      (f := f) (x := x) hconvex hx
  let h_ne_bot : ∀ y, f y ≠ ⊥ := hproper.ne_bot
  have hxEff : x ∈ interior (effective_domain f) := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨(interior_subset hx).1, ?_⟩
  intro y hy
  have hpair :
      (g (y - x) : EReal) ≤ directional_derivative f x (y - x) := by
    rw [directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain
      (f := f) (x := x) (v := y - x) hconvex hx]
    exact EReal.coe_le_coe (hg_dom (y - x))
  have hsupport :
      f y ≥ f x + directional_derivative f x (y - x) :=
    value_ge_value_add_directional_derivative_of_mem_effective_domain
      f x y hconvex h_ne_bot hxEff hy
  -- Compare the dominated linear functional against the directional-derivative support bound.
  have hsum :
      f x + (g (y - x) : EReal) ≤ f x + directional_derivative f x (y - x) := by
    simpa [add_comm] using add_le_add_left hpair (f x)
  exact le_trans hsum (by simpa [ge_iff_le] using hsupport)

/-- Every subgradient pairing of a convex function is bounded above by its directional
derivative at an interior point of its finite domain. -/
lemma subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
    {f : E → EReal} {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  have hproper : IsProperExtendedRealFunction f :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain
      (f := f) (x := x) hconvex hx
  let h_ne_bot : ∀ y, f y ≠ ⊥ := hproper.ne_bot
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      (f := f) (x := x) (d := d) hconvex hx with
    ⟨ℓ, hℓ⟩
  have hquot :
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((ℓ : ℝ) : EReal)) := hℓ
  have hdom :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • d ∈ effective_domain f := by
    filter_upwards [eventuallyMemFiniteDomainAlong (f := f) (x := x) hx d] with α hα
    exact hα.1
  have hpos :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hg
  have hpointwise :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        (g d : EReal) ≤ (f (x + α • d) - f x) / (α : EReal) := by
    filter_upwards [hdom, hpos] with α hαdom hαpos
    have hsub :
        f x + (((α * g d : ℝ) : EReal)) ≤ f (x + α • d) := by
      simpa [map_smul, smul_eq_mul, ge_iff_le, add_comm, add_left_comm, add_assoc] using
        hg.2 (x + α • d) hαdom
    have hx_top : f x ≠ ⊤ := (mem_effective_domain.mp (interior_subset hx).1).ne
    have hmule :
        (((α * g d : ℝ) : EReal)) ≤ f (x + α • d) - f x := by
      exact
        (EReal.le_sub_iff_add_le (Or.inl (h_ne_bot x)) (Or.inl hx_top)).2
          (by simpa [add_comm] using hsub)
    have hαE_pos : (0 : EReal) < (α : EReal) := by
      exact_mod_cast hαpos
    have hdiv :
        (g d : EReal) ≤ (f (x + α • d) - f x) / (α : EReal) := by
      rw [EReal.le_div_iff_mul_le hαE_pos (EReal.coe_ne_top α)]
      simpa [EReal.coe_mul, mul_comm] using hmule
    exact hdiv
  have hle :
      (g d : EReal) ≤ ((ℓ : ℝ) : EReal) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hquot hpointwise
  calc
    (g d : EReal) ≤ ((ℓ : ℝ) : EReal) := hle
    _ = directional_derivative f x d := by
      symm
      exact directional_derivative_eq_of_has_directional_derivative_at hℓ

variable [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, the directional derivative of a proper convex
function at an interior effective-domain point is the greatest of all subgradient pairings. -/
theorem directional_derivative_isGreatest_subgradient_pairings_at_interior_point
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    IsGreatest ((fun g : Module.Dual ℝ E ↦ (g d : EReal)) '' ∂f(x))
      (directional_derivative f x d) := by
  by_cases hd : d = 0
  · have hdd0 : directional_derivative f x d = 0 := by
      rw [hd]
      simpa using
        directional_derivative_nonneg_smul
          f x hconvex
          (by
            let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
            simpa [finite_domain_eq_effective_domain h_ne_bot] using hx)
          0 (by positivity) (0 : E)
    have hdd0' : directional_derivative f x 0 = 0 := by
      simpa [hd] using hdd0
    rcases subdifferential_nonempty_at_interior_point f x hconvex hx with ⟨g, hg⟩
    -- In the zero-direction branch, every pairing is exactly `0`, so the image has
    -- greatest element `0`.
    refine ⟨?_, ?_⟩
    · refine ⟨g, hg, ?_⟩
      rw [hd, hdd0']
      simp
    · intro y hy
      rcases hy with ⟨g', hg', rfl⟩
      rw [hd, hdd0']
      simp
  · rcases existsDominatedLinearFunctional_eqDirectionalDerivative
      hconvex hx hd with
      ⟨g, hg_dom, hgd⟩
    have hg_sub : g ∈ ∂f(x) :=
      dominatedLinearFunctional_memSubdifferential hconvex hx hg_dom
    -- The Hahn-Banach witness attains the claimed value, and the limit argument bounds every
    -- other subgradient pairing from above by the same directional derivative.
    refine ⟨⟨g, hg_sub, hgd⟩, ?_⟩
    intro y hy
    rcases hy with ⟨g', hg', rfl⟩
    exact subgradientPairing_leDirectionalDerivative hconvex hx hg'

/-- On a finite-dimensional real normed space, a subgradient of a proper convex function attains
its directional derivative in every direction at an interior effective-domain point. -/
theorem exists_subgradient_pairing_eq_directional_derivative_at_interior_point
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    ∃ g ∈ ∂f(x), (g d : EReal) = directional_derivative f x d := by
  rcases
      (directional_derivative_isGreatest_subgradient_pairings_at_interior_point
        hconvex hx).1 with ⟨g, hg, hg_eq⟩
  exact ⟨g, hg, hg_eq⟩

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- At an interior finite-domain point of a convex function on a finite-dimensional real
normed space, a subsingleton continuous-dual subdifferential contains a functional representing
all directional derivatives. -/
lemma exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) (hunique : (∂ₛf(x)).Subsingleton) :
    ∃ g ∈ ∂ₛf(x), ∀ d : E, directional_derivative f x d = (g d : EReal) := by
  have hproper : IsProperExtendedRealFunction f :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain (f := f) (x := x) hconvex hx
  have hx_effective : x ∈ interior (effective_domain f) :=
    interior_mono (fun _ hy ↦ hy.1) hx
  rcases strongDualSubdifferential_nonempty_at_interior_point f hconvex hx_effective with
    ⟨g, hg⟩
  refine ⟨g, hg, ?_⟩
  intro d
  have hpair :
      ∃ h ∈ ∂f(x), (h d : EReal) = directional_derivative f x d :=
    @exists_subgradient_pairing_eq_directional_derivative_at_interior_point
      E _ _ _ f hproper x d hconvex hx_effective
  rcases hpair with ⟨h, hh, hhd⟩
  have hh_strong : LinearMap.toContinuousLinearMap h ∈ ∂ₛf(x) := by
    simpa using hh
  have hh_eq : LinearMap.toContinuousLinearMap h = g := hunique hh_strong hg
  -- The directional derivative is attained by an owner subgradient, which must be the unique
  -- strong-dual witness after finite-dimensional transport.
  calc
    directional_derivative f x d = (h d : EReal) := hhd.symm
    _ = (g d : EReal) := by simpa using congrArg (fun k : StrongDual ℝ E ↦ (k d : EReal)) hh_eq

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A proper convex extended-real function on a real normed space has an algebraic
subgradient at every interior point of its effective domain. -/
theorem subdifferential_nonempty_of_proper_at_interior
    {f : E → EReal} (hproper : IsProperExtendedRealFunction f) {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    Set.Nonempty (subdifferential f x) := by
  by_cases hnonzero : ∃ d : E, d ≠ 0
  · rcases hnonzero with ⟨d, hd⟩
    rcases @existsDominatedLinearFunctional_eqDirectionalDerivative E _ _ f hproper x d
        hconvex hx hd with ⟨ζ, hζ_dom, -⟩
    exact ⟨ζ, @dominatedLinearFunctional_memSubdifferential E _ _ f hproper x
      hconvex hx ζ hζ_dom⟩
  · -- When all vectors are zero, the zero functional satisfies the support inequality.
    refine ⟨0, ?_⟩
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨interior_subset hx, ?_⟩
    intro y hy
    have hzero (v : E) : v = 0 := by
      by_contra hv
      exact hnonzero ⟨v, hv⟩
    have hyx : y = x := (hzero y).trans (hzero x).symm
    subst y
    simp

end
