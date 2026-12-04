/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import ReasLib.Analysis.Convex.StrongConvexity
public import ReasLib.Analysis.Convex.StrongConvexity.QuadraticShift
public import ReasLib.Analysis.Convex.SubgradientSelection
public import ReasLib.Topology.Order.Interval
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.Continuous
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Euclidean characterizations of strong convexity

For a proper lower semicontinuous convex function on a finite-dimensional
real inner-product space, the module proves three equivalent conditions at
a fixed positive modulus. These are strong convexity, quadratic lower support
from each Euclidean subgradient, and strong monotonicity of the Euclidean
subdifferential. It also gives the pairwise equivalences. The proof uses
line restrictions through the intrinsic interior and extends the estimates
to the boundary by lower semicontinuity and convexity.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
-/

universe u

namespace Euclidean

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong convexity of the real-valued restriction to the effective domain gives Euclidean
quadratic lower support when the modulus is positive and the function never takes the value ⊥. -/
public lemma quadraticLowerBound_of_strongConvexOn
    {f : E → EReal} {σ : ℝ} (hσ : 0 < σ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal)) :
    quadraticLowerBound f σ := by
  intro x g hg y hy
  -- Apply the algebraic-dual support estimate to the Riesz functional of the subgradient.
  have hg_owner : (((InnerProductSpace.toDualMap ℝ E g : StrongDual ℝ E) : Module.Dual ℝ E)) ∈ ∂ f(x) := by
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hg
    exact hg
  have howner :=
    subgradientQuadraticLowerBound_of_strongConvexOn
      hσ h_ne_bot hstrong x
      (g := ((InnerProductSpace.toDualMap ℝ E g : StrongDual ℝ E) : Module.Dual ℝ E))
      hg_owner y hy
  -- The Riesz functional evaluates as an inner product.
  simpa [InnerProductSpace.toDualMap_apply_apply] using howner

namespace Proof

/-- Euclidean strong monotonicity bounds the directional evaluation of an algebraic subgradient
at an interior line point in terms of the Euclidean subgradient at the base point. -/
private lemma ambientSlopeLowerBound
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hmono : euclidean_subdifferential_strong_monotonicity f σ)
    {x y : E} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {g : E} (hg : g ∈ euclideanSubdifferential f x)
    {ξ : Module.Dual ℝ E} (hξ : ξ ∈ ∂f(AffineMap.lineMap x y t)) :
    inner ℝ g (y - x) + σ * t * ‖y - x‖ ^ (2 : ℕ) ≤ ξ (y - x) := by
  rcases exists_subgradient_of_mem_dual hξ with ⟨w, hw, hw_eval⟩
  have hmono' :
      σ * ‖AffineMap.lineMap x y t - x‖ ^ (2 : ℕ) ≤
        inner ℝ (w - g) (AffineMap.lineMap x y t - x) :=
    hmono (AffineMap.lineMap x y t) x w hw g hg
  have hline_sub : AffineMap.lineMap x y t - x = t • (y - x) := by
    -- Normalize the segment displacement into the scalar-multiple form used by monotonicity.
    simpa using AffineMap.lineMap_vsub_left x y t
  have hmono'' :
      σ * (t * ‖y - x‖) ^ (2 : ℕ) ≤
        t * inner ℝ (w - g) (y - x) := by
    rw [hline_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, inner_smul_right] at hmono'
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmono'
  have hmono''' :
      σ * (t * ‖y - x‖) ^ (2 : ℕ) ≤
        t * (inner ℝ w (y - x) - inner ℝ g (y - x)) := by
    rw [inner_sub_left] at hmono''
    simpa [sub_eq_add_neg, mul_add, mul_assoc, mul_left_comm, mul_comm] using hmono''
  have hξ_eval : ξ (y - x) = inner ℝ w (y - x) := hw_eval (y - x)
  have hgap :
      σ * t * ‖y - x‖ ^ (2 : ℕ) ≤ inner ℝ w (y - x) - inner ℝ g (y - x) := by
    nlinarith [hmono''', ht.1]
  rw [hξ_eval]
  linarith

/-- Euclidean strong monotonicity gives an affine lower bound on the right derivative along
a segment from a subgradient base point to a relative-interior point of the effective domain. -/
private lemma lineRightDerivLowerBound
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (hmono : euclidean_subdifferential_strong_monotonicity f σ)
    {x y : E} {g : E} (hg : g ∈ euclideanSubdifferential f x)
    (hy : y ∈ intrinsicInterior ℝ (effective_domain f)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      inner ℝ g (y - x) + σ * t * ‖y - x‖ ^ (2 : ℕ) ≤
        derivWithin (fun s ↦ (f (AffineMap.lineMap x y s)).toReal) (Set.Ioi t) t := by
  let φ : ℝ → EReal := fun s ↦ f (AffineMap.lineMap x y s)
  have hx_owner :
      (((InnerProductSpace.toDualMap ℝ E g : StrongDual ℝ E) : Module.Dual ℝ E)) ∈ ∂ f(x) := by
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hg
    exact hg
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hx_owner).1
  have hy_dom : y ∈ effective_domain f := intrinsicInterior_subset hy
  have hφ_convex : is_convex_function φ := by
    -- Convexity is preserved by restricting `f` along the affine line through `x` and `y`.
    simpa [φ] using is_convex_function_precompose_affineMap hf_convex (AffineMap.lineMap x y)
  have hφ_dom :
      Set.Icc (0 : ℝ) 1 ⊆ effective_domain φ :=
    lineMap_mem_effectiveDomain hf_convex hx hy_dom
  intro t ht
  have hx_t_ri :
      AffineMap.lineMap x y t ∈ intrinsicInterior ℝ (effective_domain f) := by
    -- The line point is a strict convex combination of the relative-interior endpoint `y`
    -- and the effective-domain endpoint `x`.
    simpa [AffineMap.lineMap_apply_module, add_comm, add_left_comm, add_assoc] using
      convexCombo_mem_intrinsicInterior_effectiveDomain
        hf_convex hx hy ⟨ht.1, ht.2.le⟩
  rcases subdifferential_nonempty_at_relativeInterior_point f (AffineMap.lineMap x y t)
      hf_convex hx_t_ri with ⟨ξ, hξ⟩
  have hslope :
      ξ (y - x) ∈ euclideanSubdifferential φ t :=
    lineSlope_mem_subdifferential hξ
  have hslope_le :
      ξ (y - x) ≤ derivWithin (fun s ↦ (φ s).toReal) (Set.Ioi t) t :=
    slope_le_rightDeriv
      hφ_convex (fun z ↦ hf_proper.ne_bot (AffineMap.lineMap x y z)) hφ_dom ht hslope
  have hambient :
      inner ℝ g (y - x) + σ * t * ‖y - x‖ ^ (2 : ℕ) ≤ ξ (y - x) :=
    ambientSlopeLowerBound hmono ht hg hξ
  simpa [φ] using le_trans hambient hslope_le

/-- For a proper lower semicontinuous convex function, Euclidean strong monotonicity yields
quadratic lower support at every relative-interior target in the effective domain. -/
private lemma quadraticLowerBound_at_intrinsicInterior
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (hmono : euclidean_subdifferential_strong_monotonicity f σ)
    {x y g : E} (hg : g ∈ euclideanSubdifferential f x)
    (hy : y ∈ intrinsicInterior ℝ (effective_domain f)) :
    f y ≥ f x + ((inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let φ : ℝ → EReal := fun t ↦ f (AffineMap.lineMap x y t)
  have hx_owner :
      (((InnerProductSpace.toDualMap ℝ E g : StrongDual ℝ E) : Module.Dual ℝ E)) ∈ ∂ f(x) := by
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hg
    exact hg
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hx_owner).1
  have hy_dom : y ∈ effective_domain f := intrinsicInterior_subset hy
  have hφ_closed : LowerSemicontinuous φ := by
    -- Restrict the closed function `f` to the affine segment from `x` to `y`.
    simpa [φ, Function.comp] using!
      hf_closed.comp (AffineMap.lineMap_continuous (p := x) (q := y))
  have hφ_convex : is_convex_function φ := by
    -- Convexity is preserved by affine precomposition.
    simpa [φ] using is_convex_function_precompose_affineMap hf_convex (AffineMap.lineMap x y)
  have hφ_dom :
      Set.Icc (0 : ℝ) 1 ⊆ effective_domain φ :=
    lineMap_mem_effectiveDomain hf_convex hx hy_dom
  have hderiv_lower :=
    lineRightDerivLowerBound
      hf_proper hf_convex hmono hg hy
  have hendpoint :
      inner ℝ g (y - x) + (σ * ‖y - x‖ ^ (2 : ℕ)) / 2 ≤
        (φ 1).toReal - (φ 0).toReal := by
    -- Integrate the affine lower bound for the right derivative along the full segment.
    refine
      lineRestriction_endpointLowerBound_of_rightDerivLowerBound
        (φ := φ) (A := inner ℝ g (y - x)) (B := σ * ‖y - x‖ ^ (2 : ℕ))
        (fun t ↦ hf_proper.ne_bot (AffineMap.lineMap x y t)) hφ_closed hφ_convex hφ_dom ?_
    intro t ht
    simpa [φ, mul_assoc, mul_left_comm, mul_comm] using hderiv_lower t ht
  have hendpoint' :
      inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) ≤ (f y).toReal - (f x).toReal := by
    -- Normalize the endpoint formula back to the quadratic support coefficient.
    simpa [φ, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hendpoint
  have hfx :
      f x = ((((f x).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hx) (hf_proper.ne_bot x)).symm
  have hfy :
      f y = ((((f y).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hy_dom) (hf_proper.ne_bot y)).symm
  have hsupport_real :
      (f x).toReal + (inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) ≤ (f y).toReal := by
    linarith
  have hsupport_ereal :
      ((((f x).toReal +
          (inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) ≤
        ((((f y).toReal : ℝ)) : EReal) :=
    EReal.coe_le_coe hsupport_real
  -- Convert the finite real inequality to an extended-real inequality.
  rw [ge_iff_le, hfx, hfy]
  simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hsupport_ereal

/-- After subtracting the norm-square correction, quadratic lower support gives Jensen's
inequality on a chord whose left endpoint is perturbed toward the relative interior. -/
private lemma shiftedChordJensen
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (hquad : quadraticLowerBound f σ)
    {x y z : E} {t α : ℝ}
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (hz : z ∈ intrinsicInterior ℝ (effective_domain f))
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let ψ := fun p : E ↦ (f p).toReal - (σ / 2) * ‖p‖ ^ (2 : ℕ)
    ψ (AffineMap.lineMap ((1 - α) • x + α • z) y t) ≤
      (1 - t) * ψ ((1 - α) • x + α • z) + t * ψ y := by
  let xα : E := (1 - α) • x + α • z
  let u : E := AffineMap.lineMap xα y t
  let ψ : E → ℝ := fun p ↦ (f p).toReal - (σ / 2) * ‖p‖ ^ (2 : ℕ)
  have hxα_ri : xα ∈ intrinsicInterior ℝ (effective_domain f) := by
    -- Perturb `x` toward the chosen relative-interior point `z`.
    simpa [xα] using
      convexCombo_mem_intrinsicInterior_effectiveDomain hf_convex hx hz hα
  have hxα_dom : xα ∈ effective_domain f := intrinsicInterior_subset hxα_ri
  have h_one_sub_t : 1 - t ∈ Set.Ioc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hu_ri : u ∈ intrinsicInterior ℝ (effective_domain f) := by
    -- The strict chord point stays in the relative interior because `xα` is already interior.
    simpa [u, xα, AffineMap.lineMap_apply_module, add_comm, add_left_comm, add_assoc] using
      convexCombo_mem_intrinsicInterior_effectiveDomain hf_convex hy hxα_ri h_one_sub_t
  rcases subdifferential_nonempty_at_relativeInterior_point f u hf_convex hu_ri with ⟨ξ, hξ⟩
  rcases exists_subgradient_of_mem_dual hξ with ⟨w, hw, _⟩
  have hu_dom : u ∈ effective_domain f := intrinsicInterior_subset hu_ri
  have hshift_value {p : E} (hp : p ∈ effective_domain f) :
      f p - ((((σ / 2) * ‖p‖ ^ (2 : ℕ) : ℝ) : EReal)) = (((ψ p : ℝ)) : EReal) := by
    -- On the effective domain, the quadratic shift is an ordinary finite real subtraction.
    have hp_val :
        f p = ((((f p).toReal : ℝ)) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hp) (hf_proper.ne_bot p)).symm
    rw [hp_val]
    simp [ψ, EReal.coe_sub]
  have hshift_x :=
    quadraticLowerBound.shiftedSupport
      (f := f) (σ := σ) hf_proper.ne_bot hquad
      (x := u) (y := xα) (u := w) hw hxα_dom
  have hshift_y :=
    quadraticLowerBound.shiftedSupport
      (f := f) (σ := σ) hf_proper.ne_bot hquad
      (x := u) (y := y) (u := w) hw hy
  have hshift_x_real :
      ψ u + inner ℝ (w - σ • u) (xα - u) ≤ ψ xα := by
    rw [ge_iff_le, hshift_value hu_dom, hshift_value hxα_dom] at hshift_x
    have hshift_xE :
        (((ψ u + inner ℝ (w - σ • u) (xα - u) : ℝ)) : EReal) ≤
          (((ψ xα : ℝ)) : EReal) := by
      simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hshift_x
    exact_mod_cast hshift_xE
  have hshift_y_real :
      ψ u + inner ℝ (w - σ • u) (y - u) ≤ ψ y := by
    rw [ge_iff_le, hshift_value hu_dom, hshift_value hy] at hshift_y
    have hshift_yE :
        (((ψ u + inner ℝ (w - σ • u) (y - u) : ℝ)) : EReal) ≤
          (((ψ y : ℝ)) : EReal) := by
      simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hshift_y
    exact_mod_cast hshift_yE
  have hxα_sub : xα - u = t • (xα - y) := by
    -- Normalize the left displacement from the chord point.
    calc
      xα - u = xα - ((1 - t) • xα + t • y) := by rw [show u = AffineMap.lineMap xα y t by rfl,
        AffineMap.lineMap_apply_module]
      _ = t • (xα - y) := by
        calc
          xα - ((1 - t) • xα + t • y) = (xα - (1 - t) • xα) - t • y := by
            abel
          _ = t • xα - t • y := by
            have hcollect : xα - (1 - t) • xα = t • xα := by
              calc
                xα - (1 - t) • xα = (1 : ℝ) • xα - (1 - t) • xα := by simp
                _ = ((1 : ℝ) - (1 - t)) • xα := by rw [← sub_smul]
                _ = t • xα := by ring_nf
            rw [hcollect]
          _ = t • (xα - y) := by rw [smul_sub]
  have hy_sub : y - u = (1 - t) • (y - xα) := by
    -- Normalize the right displacement from the same chord point.
    calc
      y - u = y - ((1 - t) • xα + t • y) := by rw [show u = AffineMap.lineMap xα y t by rfl,
        AffineMap.lineMap_apply_module]
      _ = (1 - t) • (y - xα) := by
        calc
          y - ((1 - t) • xα + t • y) = (y - t • y) - (1 - t) • xα := by
            abel
          _ = (1 - t) • y - (1 - t) • xα := by
            have hcollect : y - t • y = (1 - t) • y := by
              calc
                y - t • y = (1 : ℝ) • y - t • y := by simp
                _ = ((1 : ℝ) - t) • y := by rw [← sub_smul]
                _ = (1 - t) • y := by ring_nf
            rw [hcollect]
          _ = (1 - t) • (y - xα) := by rw [smul_sub]
  have hcancel :
      (1 - t) * inner ℝ (w - σ • u) (xα - u) +
        t * inner ℝ (w - σ • u) (y - u) = 0 := by
    -- The weighted linear parts cancel because `u` is the affine combination
    -- `(1 - t) • xα + t • y`.
    rw [hxα_sub, hy_sub, inner_smul_right, inner_smul_right]
    have hy_neg : inner ℝ (w - σ • u) (y - xα) = -inner ℝ (w - σ • u) (xα - y) := by
      rw [show y - xα = -(xα - y) by abel, inner_neg_right]
    rw [hy_neg]
    ring
  have h_one_sub_t_nonneg : 0 ≤ 1 - t := by linarith [ht.2]
  have hweighted_x :
      (1 - t) * ψ u + (1 - t) * inner ℝ (w - σ • u) (xα - u) ≤ (1 - t) * ψ xα := by
    nlinarith [hshift_x_real, h_one_sub_t_nonneg]
  have hweighted_y :
      t * ψ u + t * inner ℝ (w - σ • u) (y - u) ≤ t * ψ y := by
    nlinarith [hshift_y_real, ht.1.le]
  have hψ_u :
      ψ u ≤ (1 - t) * ψ xα + t * ψ y := by
    -- Add the two weighted support inequalities and cancel the linear terms.
    nlinarith [hweighted_x, hweighted_y, hcancel]
  simpa [ψ, xα, u] using hψ_u

end Proof

/-- For a proper lower semicontinuous convex function on a finite-dimensional real inner-product
space, strong monotonicity of its Euclidean subdifferential implies quadratic lower support. -/
public lemma quadraticLowerBound_of_strongMonotone
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (hmono : euclidean_subdifferential_strong_monotonicity f σ) :
    quadraticLowerBound f σ := by
  intro x g hg y hy
  have hx_owner :
      (((InnerProductSpace.toDualMap ℝ E g : StrongDual ℝ E) : Module.Dual ℝ E)) ∈ ∂ f(x) := by
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hg
    exact hg
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hx_owner).1
  rcases intrinsicInterior_effectiveDomain_nonempty_of_proper_convex hf_proper hf_convex with
    ⟨z, hz⟩
  let yα : ℝ → E := AffineMap.lineMap y z
  let L : ℝ → ℝ := fun α ↦
    (f x).toReal +
      (inner ℝ g (yα α - x) + (σ / 2) * ‖yα α - x‖ ^ (2 : ℕ))
  let R : ℝ → ℝ := fun α ↦ (f (yα α)).toReal
  have hyα_cont : Continuous yα := by
    simpa [yα] using AffineMap.lineMap_continuous (p := y) (q := z)
  have hL_cont : ContinuousOn L (Set.Icc (0 : ℝ) 1) := by
    -- The affine/quadratic right-hand side is continuous in the perturbation parameter `α`.
    have hyα_sub_cont : Continuous (fun α : ℝ ↦ yα α - x) := hyα_cont.sub continuous_const
    have hinner_cont : Continuous (fun α : ℝ ↦ inner ℝ g (yα α - x)) := by
      simpa using Continuous.inner continuous_const hyα_sub_cont
    have hnormsq_cont : Continuous (fun α : ℝ ↦ ‖yα α - x‖ ^ (2 : ℕ)) :=
      hyα_sub_cont.norm.pow 2
    have hcont : Continuous L := by
      dsimp [L]
      exact continuous_const.add (hinner_cont.add (continuous_const.mul hnormsq_cont))
    exact hcont.continuousOn
  have hR_cont : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
    -- The scalar line restriction of a closed convex function is continuous on the whole segment.
    let φ : ℝ → EReal := fun α ↦ f (yα α)
    have hz_dom : z ∈ effective_domain f := intrinsicInterior_subset hz
    have hφ_closed : LowerSemicontinuous φ := by
      simpa [φ, yα, Function.comp] using!
        hf_closed.comp (AffineMap.lineMap_continuous (p := y) (q := z))
    have hφ_convex : is_convex_function φ := by
      simpa [φ, yα] using
        is_convex_function_precompose_affineMap hf_convex (AffineMap.lineMap y z)
    have hφ_dom :
        Set.Icc (0 : ℝ) 1 ⊆ effective_domain φ :=
      lineMap_mem_effectiveDomain hf_convex hy hz_dom
    simpa [R, φ, yα] using
      (continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate
        hφ_closed hφ_convex (fun α _ ↦ hf_proper.ne_bot (yα α))).mono hφ_dom
  have hinterior_bound : ∀ α ∈ Set.Ioc (0 : ℝ) 1, L α ≤ R α := by
    intro α hα
    have hyα_ri :
        yα α ∈ intrinsicInterior ℝ (effective_domain f) := by
      simpa [yα, AffineMap.lineMap_apply_module] using
        convexCombo_mem_intrinsicInterior_effectiveDomain hf_convex hy hz hα
    have hyα_dom : yα α ∈ effective_domain f := intrinsicInterior_subset hyα_ri
    have hsupport :=
      Proof.quadraticLowerBound_at_intrinsicInterior
        hf_proper hf_closed hf_convex hmono hg hyα_ri
    have hfx :
        f x = ((((f x).toReal : ℝ)) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hx) (hf_proper.ne_bot x)).symm
    have hyα_val :
        f (yα α) = ((((f (yα α)).toReal : ℝ)) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hyα_dom) (hf_proper.ne_bot (yα α))).symm
    have hsupport_real :
        (f x).toReal +
            (inner ℝ g (yα α - x) + (σ / 2) * ‖yα α - x‖ ^ (2 : ℕ)) ≤
          (f (yα α)).toReal := by
      rw [ge_iff_le, hfx, hyα_val] at hsupport
      exact_mod_cast hsupport
    simpa [L, R] using hsupport_real
  have hboundary : L 0 ≤ R 0 :=
    leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn hL_cont hR_cont hinterior_bound
  have hboundary' :
      (f x).toReal + (inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) ≤ (f y).toReal := by
    -- Evaluate the perturbation inequality at `α = 0`.
    simpa [L, R, yα] using hboundary
  have hfx :
      f x = ((((f x).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hx) (hf_proper.ne_bot x)).symm
  have hfy :
      f y = ((((f y).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hy) (hf_proper.ne_bot y)).symm
  have hboundaryE :
      ((((f x).toReal +
          (inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) ≤
        ((((f y).toReal : ℝ)) : EReal) :=
    EReal.coe_le_coe hboundary'
  -- Convert the endpoint inequality to extended-real quadratic support.
  rw [ge_iff_le, hfx, hfy]
  simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hboundaryE

/-- For a proper lower semicontinuous convex function on a finite-dimensional real inner-product
space, Euclidean quadratic lower support with a positive modulus implies strong convexity. -/
public lemma stronglyConvex_of_quadraticLowerBound
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (hquad : quadraticLowerBound f σ) :
    is_strongly_convex_function f σ := by
  rw [is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq
    f σ hσ hf_proper.ne_bot]
  let ψ : E → ℝ := fun p ↦ (f p).toReal - (σ / 2) * ‖p‖ ^ (2 : ℕ)
  rcases intrinsicInterior_effectiveDomain_nonempty_of_proper_convex hf_proper hf_convex with
    ⟨z, hz⟩
  have hz_dom : z ∈ effective_domain f := intrinsicInterior_subset hz
  have hψ_line_cont {p q : E} (hp : p ∈ effective_domain f) (hq : q ∈ effective_domain f) :
      ContinuousOn (fun α : ℝ ↦ ψ (AffineMap.lineMap p q α)) (Set.Icc (0 : ℝ) 1) := by
    let φ : ℝ → EReal := fun α ↦ f (AffineMap.lineMap p q α)
    have hφ_closed : LowerSemicontinuous φ := by
      -- Restrict the closed function `f` to a fixed affine segment.
      simpa [φ, Function.comp] using!
        hf_closed.comp (AffineMap.lineMap_continuous (p := p) (q := q))
    have hφ_convex : is_convex_function φ := by
      -- Convexity is preserved by affine precomposition.
      simpa [φ] using is_convex_function_precompose_affineMap hf_convex (AffineMap.lineMap p q)
    have hφ_dom :
        Set.Icc (0 : ℝ) 1 ⊆ effective_domain φ :=
      lineMap_mem_effectiveDomain hf_convex hp hq
    have htoReal_cont :
        ContinuousOn (fun α ↦ (φ α).toReal) (Set.Icc (0 : ℝ) 1) := by
      exact
        (continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate
          hφ_closed hφ_convex (fun α _ ↦ hf_proper.ne_bot (AffineMap.lineMap p q α))).mono hφ_dom
    have hquad_cont :
        ContinuousOn (fun α : ℝ ↦ (σ / 2) * ‖AffineMap.lineMap p q α‖ ^ (2 : ℕ))
          (Set.Icc (0 : ℝ) 1) := by
      exact (continuous_const.mul ((AffineMap.lineMap_continuous (p := p) (q := q)).norm.pow 2)).continuousOn
    simpa [ψ, φ] using! htoReal_cont.sub hquad_cont
  refine ⟨effective_domain_convex_of_is_convex_function hf_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    subst ha0
    subst hb1
    simp
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    subst hb0
    subst ha1
    simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (by simpa [eq_comm] using ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (by simpa [eq_comm] using hb0)
  have hb_strict : b ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact hb_pos
    · linarith
  have ha_eq : a = 1 - b := by linarith
  have hb_le_one : b ≤ 1 := by linarith
  let xα : ℝ → E := AffineMap.lineMap x z
  let L : ℝ → ℝ := fun α ↦ ψ (AffineMap.lineMap (xα α) y b)
  let R : ℝ → ℝ := fun α ↦ (1 - b) * ψ (xα α) + b * ψ y
  have hL_cont : ContinuousOn L (Set.Icc (0 : ℝ) 1) := by
    let p₀ : E := AffineMap.lineMap x y b
    let p₁ : E := AffineMap.lineMap z y b
    let A : E →ᵃ[ℝ] E := (AffineMap.lineMap (AffineMap.id ℝ E) (AffineMap.const ℝ E y)) b
    have hdom_convex := effective_domain_convex_of_is_convex_function hf_convex
    have hp₀ : p₀ ∈ effective_domain f := by
      -- The perturbed left endpoint lies on the original chord from `x` to `y`.
      dsimp [p₀]
      simpa [AffineMap.lineMap_apply_module, add_comm, add_left_comm, add_assoc] using
        hdom_convex hx hy (sub_nonneg.mpr hb_le_one) hb (by linarith)
    have hp₁ : p₁ ∈ effective_domain f := by
      -- The perturbed right endpoint lies on the corresponding chord from `z` to `y`.
      dsimp [p₁]
      simpa [AffineMap.lineMap_apply_module, add_comm, add_left_comm, add_assoc] using
        hdom_convex hz_dom hy (sub_nonneg.mpr hb_le_one) hb (by linarith)
    have hline_eq_fun :
        (fun β : ℝ ↦ AffineMap.lineMap (xα β) y b) =
          fun β : ℝ ↦ AffineMap.lineMap p₀ p₁ β := by
      funext β
      change A (xα β) = AffineMap.lineMap p₀ p₁ β
      rw [AffineMap.apply_lineMap]
      simp [A, p₀, p₁]
    have hψ_eq_fun :
        (fun β : ℝ ↦ ψ (AffineMap.lineMap (xα β) y b)) =
          fun β : ℝ ↦ ψ (AffineMap.lineMap p₀ p₁ β) :=
      congrArg (fun fline : ℝ → E ↦ fun β : ℝ ↦ ψ (fline β)) hline_eq_fun
    change ContinuousOn (fun β : ℝ ↦ ψ (AffineMap.lineMap (xα β) y b)) (Set.Icc (0 : ℝ) 1)
    simpa [hψ_eq_fun] using hψ_line_cont hp₀ hp₁
  have hR_cont : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
    have hxα_cont : ContinuousOn (fun α : ℝ ↦ ψ (xα α)) (Set.Icc (0 : ℝ) 1) := by
      simpa [xα] using hψ_line_cont hx hz_dom
    have hconst : ContinuousOn (fun _ : ℝ ↦ b * ψ y) (Set.Icc (0 : ℝ) 1) := continuousOn_const
    simpa [R] using! (hxα_cont.const_smul (1 - b)).add hconst
  have hinterior_jensen : ∀ α ∈ Set.Ioc (0 : ℝ) 1, L α ≤ R α := by
    intro α hα
    have hshift :=
      Proof.shiftedChordJensen
        hf_proper hf_convex hquad hx hy hz hb_strict hα
    simpa [L, R, xα, ψ, AffineMap.lineMap_apply_module] using hshift
  have hboundary : L 0 ≤ R 0 :=
    leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn hL_cont hR_cont hinterior_jensen
  -- Evaluate the closed perturbation inequality at `α = 0`.
  simpa [L, R, xα, ψ, ha_eq, AffineMap.lineMap_apply_module, add_comm, add_left_comm, add_assoc]
    using hboundary

/-- For a proper lower semicontinuous convex function on a finite-dimensional real inner-product
space and a positive modulus, strong convexity, Euclidean quadratic lower support, and strong
monotonicity of the Euclidean subdifferential are equivalent. -/
public theorem stronglyConvex_tfae
    [FiniteDimensional ℝ E] (f : E → EReal) (σ : ℝ) (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    List.TFAE
      [is_strongly_convex_function f σ,
        quadraticLowerBound f σ,
        euclidean_subdifferential_strong_monotonicity f σ] := by
  tfae_have 1 → 2 := by
    intro hstrong
    -- Use strong convexity of the real-valued restriction to the effective domain.
    exact
      quadraticLowerBound_of_strongConvexOn
        hstrong.sigma_pos hstrong.ne_bot
        (strongConvexOn_toReal_of_is_strongly_convex_function hstrong)
  tfae_have 2 → 3 := by
    intro hquad
    -- Add the two Euclidean support inequalities directly.
    exact
      strongMonotone_of_quadraticLowerBound
        hf_proper.ne_bot hquad
  tfae_have 2 → 1 := by
    intro hquad
    -- Recover strong convexity directly from the Euclidean quadratic lower support inequality.
    exact
      stronglyConvex_of_quadraticLowerBound
        hσ hf_proper hf_closed hf_convex hquad
  tfae_have 3 → 2 := by
    intro hmono
    exact
      quadraticLowerBound_of_strongMonotone
        hf_proper hf_closed hf_convex hmono
  tfae_finish

/-- For a proper lower semicontinuous convex function on a finite-dimensional real inner-product
space and a positive modulus, strong convexity is equivalent to Euclidean quadratic lower support. -/
public theorem stronglyConvex_iff_quadraticLowerBound
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    is_strongly_convex_function f σ ↔ quadraticLowerBound f σ := by
  -- Read off the first and second clauses from the assembled TFAE.
  exact
    List.TFAE.out
      (stronglyConvex_tfae
        f σ hσ hf_proper hf_closed hf_convex)
      0 1
      (by rfl)
      (by rfl)

/-- For a proper lower semicontinuous convex function on a finite-dimensional real inner-product
space and a positive modulus, Euclidean quadratic lower support is equivalent to strong monotonicity
of its Euclidean subdifferential. -/
public theorem quadraticLowerBound_iff_strongMonotone
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    quadraticLowerBound f σ ↔
      euclidean_subdifferential_strong_monotonicity f σ := by
  -- Read off the second and third clauses from the assembled TFAE.
  exact
    List.TFAE.out
      (stronglyConvex_tfae
        f σ hσ hf_proper hf_closed hf_convex)
      1 2
      (by rfl)
      (by rfl)

/-- Strong convexity is equivalent to strong monotonicity of the Euclidean subdifferential under
properness, lower semicontinuity, convexity, and finite-dimensionality. -/
public theorem is_strongly_convex_function_iff_euclidean_strong_monotonicity
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    is_strongly_convex_function f σ ↔
      _root_.Euclidean.euclidean_subdifferential_strong_monotonicity f σ := by
  exact (stronglyConvex_tfae f σ hσ hf_proper hf_closed hf_convex).out
    0 2 (by rfl) (by rfl)

end Euclidean

