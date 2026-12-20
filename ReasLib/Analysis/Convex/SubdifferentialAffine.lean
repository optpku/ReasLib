/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Subdifferentials under affine precomposition

The dual of the linear part of an affine map pulls subgradients of an
extended-real function back to subgradients of the composition. For a
convex function, this inclusion is an equality when the source space is
finite-dimensional and the image point lies in the interior of the
finite domain. The reverse inclusion uses annihilation of the kernel
and extension of a functional dominated by the directional derivative.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

universe u v

section

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]

/-- Pullback through the linear part of an affine map sends subgradients at its image to
subgradients of the precomposition. -/
theorem subdifferential_precompose_affineMap_subset
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V) :
    φ.linear.dualMap '' ∂ f(φ x) ⊆
      ∂ (fun y ↦ f (φ y))(x) := by
  intro g hg
  rcases hg with ⟨d, hd, rfl⟩
  rw [mem_subdifferential] at hd ⊢
  -- Pull the effective-domain condition back through the affine map.
  refine ⟨by simpa [effective_domain] using hd.1, ?_⟩
  intro y
  -- Reindex the supporting inequality along the affine image `φ y`.
  have hineq := hd.2 (φ y)
  have hrewrite :
      (d (φ y - φ x) : EReal) = (d (φ.linear (y - x)) : EReal) := by
    exact congrArg (fun z : ℝ ↦ (z : EReal))
      (congrArg d (φ.linear_apply_vsub y x).symm)
  rw [hrewrite] at hineq
  simpa [LinearMap.dualMap_apply] using hineq

end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior finite-domain image point of a convex function, every subgradient of its
affine precomposition annihilates the kernel of the linear part. -/
lemma subgradient_precompose_affineMap_mem_dualAnnihilator
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ V}
    (hg : g ∈ ∂(fun y ↦ f (φ y))(x)) :
    g ∈ φ.linear.ker.dualAnnihilator := by
  let h : V → EReal := fun y ↦ f (φ y)
  let hconvex_pre : is_convex_function h :=
    is_convex_function_precompose_affineMap hconvex φ
  have hx_pre :
      x ∈ interior (finite_domain h) :=
    mem_interior_finiteDomain_precompose_affineMap f φ x hφx
  have hproper : IsProperExtendedRealFunction h :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain
      h x hconvex_pre hx_pre
  have hne_bot : ∀ y ∈ effective_domain h, h y ≠ ⊥ := fun y _ ↦
    hproper.ne_bot y
  rw [Submodule.mem_dualAnnihilator]
  intro k hk
  rw [mem_subdifferential] at hg
  have hx_dom : x ∈ effective_domain h := hg.1
  have hk_plus_value : h (x + k) = h x := by
    -- Along the kernel fiber, the affine map has the same image.
    have hker : φ.linear k = 0 := by
      simpa using hk
    have hmap : φ (x + k) = φ x := by
      rw [show x + k = k +ᵥ x by simp [vadd_eq_add, add_comm]]
      simpa [vadd_eq_add, hker] using φ.map_vadd x k
    exact congrArg f hmap
  have hk_minus_value : h (x - k) = h x := by
    -- The same fiber argument applies to the opposite direction.
    have hker : φ.linear k = 0 := by
      simpa using hk
    have hmap : φ (x - k) = φ x := by
      rw [show x - k = (-k) +ᵥ x by simp [vadd_eq_add, sub_eq_add_neg, add_comm]]
      simpa [vadd_eq_add, hker] using φ.map_vadd x (-k)
    exact congrArg f hmap
  have hk_plus_dom : x + k ∈ effective_domain h := by
    simpa [hk_plus_value] using hx_dom
  have hk_minus_dom : x - k ∈ effective_domain h := by
    simpa [hk_minus_value] using hx_dom
  have hplus : g k ≤ 0 := by
    have hsub :=
      subgradient_eval_le_toReal_sub h x (x + k) hne_bot hx_dom hk_plus_dom hg
    simpa [h, hk_plus_value] using hsub
  have hminus : -g k ≤ 0 := by
    have hsub :=
      subgradient_eval_le_toReal_sub h x (x - k) hne_bot hx_dom hk_minus_dom hg
    have hneg : g (-k) ≤ 0 := by
      simpa [h, hk_minus_value] using hsub
    simpa [map_neg] using hneg
  linarith

/-- A subgradient of an affine precomposition is bounded by the directional derivative of the
convex function in the transported direction at an interior finite-domain image point. -/
lemma subgradient_precompose_affineMap_le_targetDirectionalDerivative
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ V}
    (hg : g ∈ ∂(fun y ↦ f (φ y))(x)) (v : V) :
    g v ≤ (directional_derivative f (φ x) (φ.linear v)).toReal := by
  let h : V → EReal := fun y ↦ f (φ y)
  let hconvex_pre : is_convex_function h :=
    is_convex_function_precompose_affineMap hconvex φ
  have hx_pre :
      x ∈ interior (finite_domain h) :=
    mem_interior_finiteDomain_precompose_affineMap f φ x hφx
  have hpair :
      (g v : EReal) ≤ directional_derivative h x v :=
    subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
      hconvex_pre hx_pre hg
  -- Rewrite the pullback directional derivative into the target derivative of `f`.
  rw [directional_derivative_precompose_affineMap] at hpair
  rw [directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain
    hconvex hφx] at hpair
  exact_mod_cast hpair

/-- At an interior finite-domain image point of a convex function, the subdifferential of its
affine precomposition equals the image of its subdifferential under the dual of the linear part. -/
theorem subdifferential_precompose_affineMap_eq
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f)) :
    ∂ (fun y ↦ f (φ y))(x) =
      φ.linear.dualMap '' ∂ f(φ x) := by
  -- The weak inclusion is already available; only the reverse inclusion needs work.
  apply Set.Subset.antisymm
  · intro g hg
    have hann :
        g ∈ φ.linear.ker.dualAnnihilator :=
      subgradient_precompose_affineMap_mem_dualAnnihilator
        f φ x hconvex hφx hg
    let gQuot : Module.Dual ℝ (V ⧸ φ.linear.ker) :=
      (Submodule.dualQuotEquivDualAnnihilator (φ.linear.ker)).symm ⟨g, hann⟩
    let rangeToQuot : φ.linear.range ≃ₗ[ℝ] V ⧸ φ.linear.ker :=
      φ.linear.quotKerEquivRange.symm
    let gRange : Module.Dual ℝ φ.linear.range :=
      gQuot.comp rangeToQuot.toLinearMap
    let fRange : E →ₗ.[ℝ] ℝ := LinearPMap.mk φ.linear.range gRange
    let N : E → ℝ := fun z ↦ (directional_derivative f (φ x) z).toReal
    obtain ⟨hN_hom, hN_add⟩ :=
      directionalDerivativeToRealSublinear_of_memInterior_finiteDomain
        hconvex hφx
    have hf_le : ∀ z : fRange.domain, fRange z ≤ N z := by
      intro z
      rcases z with ⟨z, hz⟩
      rcases hz with ⟨v, rfl⟩
      -- Evaluate the factorized functional on a represented range point.
      have hgRange :
          gRange ⟨φ.linear v, LinearMap.mem_range_self φ.linear v⟩ = g v := by
        dsimp [gRange, gQuot]
        rw [LinearMap.quotKerEquivRange_symm_apply_image]
        rw [Submodule.mkQ_apply]
        rw [Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
        rfl
      simpa [fRange, N, hgRange] using
        subgradient_precompose_affineMap_le_targetDirectionalDerivative
          f φ x hconvex hφx hg v
    obtain ⟨d, hd_ext, hd_le⟩ :=
      exists_extension_of_le_sublinear fRange N hN_hom hN_add hf_le
    have hd_sub : d ∈ ∂ f(φ x) :=
      dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain
        hconvex hφx hd_le
    refine ⟨d, hd_sub, ?_⟩
    ext v
    -- The extension agrees with the range factorization on `range φ.linear`.
    have hd_eq :
        d (φ.linear v) =
          gRange ⟨φ.linear v, LinearMap.mem_range_self φ.linear v⟩ :=
      hd_ext ⟨φ.linear v, LinearMap.mem_range_self φ.linear v⟩
    have hgRange :
        gRange ⟨φ.linear v, LinearMap.mem_range_self φ.linear v⟩ = g v := by
      dsimp [gRange, gQuot]
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rw [Submodule.mkQ_apply]
      rw [Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
      rfl
    simpa [LinearMap.dualMap_apply] using hd_eq.trans hgRange
  · exact subdifferential_precompose_affineMap_subset f φ x

end

end
