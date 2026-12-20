/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convex.GradientMonotonicity
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hessian criteria for convexity

A twice continuously differentiable real function on an open convex
set is convex there precisely when its second Fréchet derivative
within that set is positive semidefinite. In a real Hilbert space,
this is equivalent to positivity of the Hessian operator or
nonnegativity of its quadratic form in every direction. Hessian
positivity also gives monotonicity of the gradient on the set.

`ConvexAnalysis.HasPositiveDefiniteHessianOn` additionally requires
strict positivity of the quadratic form in every nonzero direction.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapters 2 and 5.
-/

@[expose] public section

noncomputable section

section

open Filter Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Set F} {φ : F → ℝ}

/-- Restricting a convex function to an affine line preserves convexity on
the line preimage of the domain. -/
private lemma line_preimage_convexOn
    (hφ : ConvexOn ℝ G φ) (x v : F) :
    ConvexOn ℝ {t : ℝ | x + t • v ∈ G} (fun t : ℝ ↦ φ (x + t • v)) := by
  let γ : ℝ →ᵃ[ℝ] F := AffineMap.lineMap x (x + v)
  -- The affine line `t ↦ x + t • v` is an affine precomposition of `φ`.
  have hγ : (fun t : ℝ ↦ x + t • v) = (γ : ℝ → F) := by
    funext t
    simp [γ, AffineMap.lineMap_apply_module', add_comm]
  change ConvexOn ℝ ((fun t : ℝ ↦ x + t • v) ⁻¹' G) (φ ∘ fun t : ℝ ↦ x + t • v)
  rw [hγ]
  exact hφ.comp_affineMap γ

/-- The within second derivative of a twice continuously differentiable function on an open
set is symmetric at each point of the set. -/
private lemma secondDerivativeBilinWithin_isSymm
    (hG_open : IsOpen G) (hφ_c2 : ContDiffOn ℝ 2 φ G)
    (x : F) (hx : x ∈ G) :
    (bilinearIteratedFDerivWithinTwo ℝ φ G x).IsSymm := by
  rw [LinearMap.isSymm_def]
  intro v w
  have hsymm :=
    (hφ_c2 x hx).isSymmSndFDerivWithinAt (by norm_num : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))
      (hG_open.uniqueDiffOn) (by simpa [hG_open.interior_eq] using subset_closure hx) hx
  -- Symmetry of the iterated Fréchet derivative specializes to symmetry of the associated bilinear
  -- form on pairs of directions.
  have hswap :
      iteratedFDerivWithin ℝ 2 φ G x ![v, w] =
        iteratedFDerivWithin ℝ 2 φ G x ![w, v] :=
    hsymm.iteratedFDerivWithin_cons (hG_open.uniqueDiffOn) hx
  simpa only [RingHom.id_apply,
    bilinearIteratedFDerivWithinTwo_eq_iteratedFDeriv (𝕜 := ℝ) φ hG_open.uniqueDiffOn hx]
    using hswap

/-- At a parameter whose line point lies in the open domain, the derivative of the restriction
is the within Fréchet derivative applied to the line direction. -/
private lemma hasDerivAt_line_restriction_at
    (hG_open : IsOpen G) (hφ_c2 : ContDiffOn ℝ 2 φ G)
    {x v : F} {t : ℝ} (ht : x + t • v ∈ G) :
    HasDerivAt (fun s : ℝ ↦ φ (x + s • v)) ((fderivWithin ℝ φ G (x + t • v)) v) t := by
  let L : ℝ →L[ℝ] F :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hφ :
      HasFDerivWithinAt φ (fderivWithin ℝ φ G (x + t • v)) G (L t + x) := by
    simpa [L, add_comm, add_left_comm, add_assoc] using
      ((hφ_c2.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) (x + t • v) ht).hasFDerivWithinAt
  have hL : HasFDerivAt (fun s : ℝ ↦ L s + x) L t := by
    simpa [L] using (L.hasFDerivAt.add_const x)
  have hmem : ∀ᶠ s : ℝ in 𝓝 t, L s + x ∈ G := by
    have hcont : Continuous fun s : ℝ ↦ L s + x := L.continuous.add continuous_const
    have ht' : L t + x ∈ G := by
      simpa [L, add_comm, add_left_comm, add_assoc] using ht
    exact hcont.continuousAt.preimage_mem_nhds (hG_open.mem_nhds ht')
  -- Apply the chain rule to the affine line map at the parameter `t`.
  simpa [L, add_comm, add_left_comm, add_assoc] using! hφ.comp_hasDerivAt t hL hmem

/-- Along an affine line, the derivative of the first-derivative formula
recovers the quadratic form of the second derivative at every parameter value. -/
private lemma hasDerivAt_line_restriction_fderiv_at
    (hG_open : IsOpen G) (hφ_c2 : ContDiffOn ℝ 2 φ G)
    {x v : F} {t : ℝ} (ht : x + t • v ∈ G) :
    HasDerivAt (fun s : ℝ ↦ (fderivWithin ℝ φ G (x + s • v)) v)
      (bilinearIteratedFDerivWithinTwo ℝ φ G (x + t • v) v v) t := by
  let L : ℝ →L[ℝ] F :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hφ₁ : ContDiffOn ℝ 1 (fderivWithin ℝ φ G) G := by
    simpa using
      hφ_c2.fderivWithin hG_open.uniqueDiffOn
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
  have hφ :
      HasFDerivWithinAt (fun y ↦ (fderivWithin ℝ φ G y) v)
        (((ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderivWithin ℝ (fderivWithin ℝ φ G) G (x + t • v)))) G (L t + x) := by
    have hfd :
        HasFDerivWithinAt (fderivWithin ℝ φ G)
          (fderivWithin ℝ (fderivWithin ℝ φ G) G (x + t • v)) G (L t + x) := by
      simpa [L, add_comm, add_left_comm, add_assoc] using
        ((hφ₁.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) (x + t • v) ht).hasFDerivWithinAt
    simpa [Function.comp] using!
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasFDerivWithinAt (L t + x) hfd
  have hL : HasFDerivAt (fun s : ℝ ↦ L s + x) L t := by
    simpa [L] using (L.hasFDerivAt.add_const x)
  have hmem : ∀ᶠ s : ℝ in 𝓝 t, L s + x ∈ G := by
    have hcont : Continuous fun s : ℝ ↦ L s + x := L.continuous.add continuous_const
    have ht' : L t + x ∈ G := by
      simpa [L, add_comm, add_left_comm, add_assoc] using ht
    exact hcont.continuousAt.preimage_mem_nhds (hG_open.mem_nhds ht')
  -- Differentiate the first-derivative expression once more along the same affine line.
  simpa [L, bilinearIteratedFDerivWithinTwo, add_comm, add_left_comm, add_assoc] using!
    hφ.comp_hasDerivAt t hL hmem

/-- A twice continuously differentiable real-valued function on an open convex set is convex
exactly when its within second derivative is positive semidefinite at every point of the set. -/
theorem convexOn_iff_bilinearIteratedFDerivWithinTwo_isPosSemidef
    (hG_open : IsOpen G) (hG_convex : Convex ℝ G) (hφ_c2 : ContDiffOn ℝ 2 φ G) :
    ConvexOn ℝ G φ ↔
      ∀ x ∈ G, (bilinearIteratedFDerivWithinTwo ℝ φ G x).IsPosSemidef := by
  constructor
  · intro hφ x hx
    refine LinearMap.isPosSemidef_def.2 ?_
    refine ⟨secondDerivativeBilinWithin_isSymm hG_open hφ_c2 x hx, ?_⟩
    rw [LinearMap.isNonneg_def]
    intro v
    let D : Set ℝ := {t : ℝ | x + t • v ∈ G}
    let k : ℝ → ℝ := fun t ↦ (fderivWithin ℝ φ G (x + t • v)) v
    have hconv : ConvexOn ℝ D (fun t : ℝ ↦ φ (x + t • v)) :=
      line_preimage_convexOn hφ x v
    have hD_open : IsOpen D := by
      exact hG_open.preimage (show Continuous (fun t : ℝ ↦ x + t • v) by fun_prop)
    have hD0 : (0 : ℝ) ∈ D := by
      simpa [D] using hx
    have hmono : MonotoneOn k D := by
      intro s hs t ht hst
      have hs_eq : k s = deriv (fun u : ℝ ↦ φ (x + u • v)) s := by
        symm
        exact (hasDerivAt_line_restriction_at hG_open hφ_c2 hs).deriv
      have ht_eq : k t = deriv (fun u : ℝ ↦ φ (x + u • v)) t := by
        symm
        exact (hasDerivAt_line_restriction_at hG_open hφ_c2 ht).deriv
      rw [hs_eq, ht_eq]
      exact hconv.monotoneOn_deriv
        (fun u hu ↦
          (hasDerivAt_line_restriction_at hG_open hφ_c2 hu).differentiableAt)
        hs ht hst
    -- A monotone first-derivative field has nonnegative derivative, which is exactly the
    -- quadratic form of the second derivative in direction `v`.
    have hnonneg : 0 ≤ derivWithin k D 0 := hmono.derivWithin_nonneg
    have hk : derivWithin k D 0 = bilinearIteratedFDerivWithinTwo ℝ φ G x v v := by
      have hderiv :
          HasDerivWithinAt k (bilinearIteratedFDerivWithinTwo ℝ φ G x v v) D 0 :=
        by
          have hderivAt :=
            hasDerivAt_line_restriction_fderiv_at hG_open hφ_c2 hD0
          have hderivWithin :
              HasDerivWithinAt
                (fun s : ℝ ↦ (fderivWithin ℝ φ G (x + s • v)) v)
                (bilinearIteratedFDerivWithinTwo ℝ φ G x v v) D 0 :=
            by
              simpa [zero_smul] using hderivAt.hasDerivWithinAt
          simpa [k, D, zero_smul] using
            hderivWithin
      exact hderiv.derivWithin (hD_open.uniqueDiffWithinAt hD0)
    simpa [D, k] using hnonneg.trans_eq hk
  · intro hH
    rw [ConvexOn]
    refine ⟨hG_convex, ?_⟩
    intro x hx y hy a b ha hb hab
    let v : F := y - x
    let D : Set ℝ := {t : ℝ | x + t • v ∈ G}
    let g : ℝ → ℝ := fun t ↦ φ (x + t • v)
    let g' : ℝ → ℝ := fun t ↦ (fderivWithin ℝ φ G (x + t • v)) v
    let g'' : ℝ → ℝ := fun t ↦ bilinearIteratedFDerivWithinTwo ℝ φ G (x + t • v) v v
    have hD_convex : Convex ℝ D := by
      let γ : ℝ →ᵃ[ℝ] F := AffineMap.lineMap x (x + v)
      have hγ : (fun t : ℝ ↦ x + t • v) = (γ : ℝ → F) := by
        funext t
        simp [γ, AffineMap.lineMap_apply_module', add_comm]
      change Convex ℝ ((fun t : ℝ ↦ x + t • v) ⁻¹' G)
      rw [hγ]
      exact hG_convex.affine_preimage γ
    have hD0 : (0 : ℝ) ∈ D := by
      simpa [D, v] using hx
    have hD1 : (1 : ℝ) ∈ D := by
      simpa [D, v] using hy
    have hD_open : IsOpen D := by
      exact hG_open.preimage (show Continuous (fun t : ℝ ↦ x + t • v) by fun_prop)
    have hD_int : interior D = D := interior_eq_iff_isOpen.mpr hD_open
    have hg_convex : ConvexOn ℝ D g := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (f' := g') (f'' := g'')
        hD_convex ?_ ?_ ?_ ?_
      · -- The line restriction is continuous on its natural domain.
        have hφ_cont : ContinuousOn φ G := hφ_c2.continuousOn
        exact hφ_cont.comp
          (show ContinuousOn (fun t : ℝ ↦ x + t • v) D by fun_prop)
          fun _ ht ↦ ht
      · -- The first derivative of the line restriction is given by the ambient Fréchet derivative.
        intro t ht
        have htD : t ∈ D := by
          simpa [hD_int] using ht
        simpa [g', g, D, v] using
          (hasDerivAt_line_restriction_at hG_open hφ_c2 htD).hasDerivWithinAt
      · -- Differentiating once more yields the quadratic form of the second derivative.
        intro t ht
        have htD : t ∈ D := by
          simpa [hD_int] using ht
        have hderivAt :=
          hasDerivAt_line_restriction_fderiv_at hG_open hφ_c2 htD
        have hderivWithin :
            HasDerivWithinAt
              (fun s : ℝ ↦ (fderivWithin ℝ φ G (x + s • v)) v)
              (bilinearIteratedFDerivWithinTwo ℝ φ G (x + t • v) v v)
              D t :=
          hderivAt.hasDerivWithinAt
        simpa [g'', g', D, v, hD_int] using
          hderivWithin
      · intro t ht
        have htD : t ∈ D := by
          simpa [hD_int] using ht
        exact (hH (x + t • v) htD).isNonneg.nonneg v
    have hineq : φ (x + b • v) ≤ a * φ x + b * φ y := by
      simpa [g, v, smul_eq_mul] using hg_convex.2 hD0 hD1 ha hb hab
    -- Evaluate the convexity inequality for the line restriction at the parameter `b`, where
    -- `x + b • (y - x) = a • x + b • y`.
    have hb_eq : x + b • v = a • x + b • y := by
      calc
        x + b • v = (1 - b) • x + b • y := by
          change x + b • (y - x) = (1 - b) • x + b • y
          rw [smul_sub, sub_smul, one_smul]
          abel
        _ = a • x + b • y := by rw [show 1 - b = a by linarith]
    exact hb_eq.symm ▸ hineq

end

section

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A C² function on an open convex set C has a monotone gradient on C if its Hessian
is positive semidefinite at every point of C. -/
lemma gradientMonotoneOn_of_hessian_isPositive (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, (hessian J f).IsPositive) :
    GradientMonotoneOn J C := by
  rw [gradientMonotoneOn_iff]
  intro f₁ f₂ hf₁ hf₂
  let g : ℝ → ℝ := fun t ↦ inner ℝ (gradient J (AffineMap.lineMap f₂ f₁ t)) (f₁ - f₂)
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- The segment-gradient is differentiable at every point of the closed interval.
    exact (hasDerivAt_inner_gradient_lineMap J
      (hJ.contDiffAt (hOpen.mem_nhds (hC.lineMap_mem hf₂ hf₁ ht)))).continuousAt.continuousWithinAt
  have hgMono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    -- Nonnegative Hessian quadratic forms force monotonicity of the segment-gradient.
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦
      inner ℝ (hessian J (AffineMap.lineMap f₂ f₁ t) (f₁ - f₂)) (f₁ - f₂))
      (convex_Icc (0 : ℝ) 1) hgCont
      ?_ ?_
    · intro t ht
      exact (hasDerivAt_inner_gradient_lineMap J
        (hJ.contDiffAt
          (hOpen.mem_nhds (hC.lineMap_mem hf₂ hf₁ (interior_subset ht))))).hasDerivWithinAt
    · intro t ht
      exact (hHess _ (hC.lineMap_mem hf₂ hf₁ (interior_subset ht))).inner_nonneg_left (f₁ - f₂)
  have h01 : g 0 ≤ g 1 := hgMono (by simp) (by simp) zero_le_one
  -- Evaluate the monotonicity inequality at the segment endpoints.
  simpa [g, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, inner_sub_left, sub_nonneg]
    using h01

/-- The Hessian of a C² convex function on an open convex set is positive semidefinite
at every point of the set. -/
lemma hessian_isPositive_of_convexOn (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hconv : ConvexOn ℝ C J) :
    ∀ f ∈ C, (hessian J f).IsPositive := by
  intro f hf
  have hJf : ContDiffAt ℝ 2 J f := hJ.contDiffAt (hOpen.mem_nhds hf)
  have hB := (convexOn_iff_bilinearIteratedFDerivWithinTwo_isPosSemidef hOpen hC hJ).1 hconv f hf
  refine (ContinuousLinearMap.isPositive_iff' (hessian J f)).2
    ⟨hessian_isSelfAdjoint hJf, fun v ↦ ?_⟩
  have hv := LinearMap.isNonneg_def.mp hB.isNonneg v
  rw [bilinearIteratedFDerivWithinTwo_eq_iteratedFDeriv J hOpen.uniqueDiffOn hf,
    iteratedFDerivWithin_eq_iteratedFDeriv hOpen.uniqueDiffOn hJf hf] at hv
  rwa [hessian_apply_inner]

variable {Q : Set H} {f : H → ℝ}

/-- A twice continuously differentiable function on an open convex subset of a real Hilbert
space is convex there if and only if its Hessian is positive at every point of the set.
The forward implication uses the second derivative along affine lines. For the reverse
implication, Hessian positivity gives gradient monotonicity along segments. -/
theorem Hessian.convexOn_iff_hessian_isPositive
    (hQ_open : IsOpen Q) (hQ_conv : Convex ℝ Q) (hf_C2 : ContDiffOn ℝ 2 f Q) :
    ConvexOn ℝ Q f ↔ ∀ x ∈ Q, (hessian f x).IsPositive := by
  have hDiff : ∀ x ∈ Q, DifferentiableAt ℝ f x := by
    intro x hx
    -- The `C²` hypothesis supplies pointwise Fréchet differentiability.
    exact (hf_C2.contDiffAt (hQ_open.mem_nhds hx)).differentiableAt (by norm_num)
  constructor
  · -- Convexity implies Hessian positivity pointwise.
    intro hconv
    exact hessian_isPositive_of_convexOn f hQ_conv hQ_open hf_C2 hconv
  · -- Positive Hessians imply convexity via gradient monotonicity.
    intro hHess
    exact (convexOn_iff_gradientMonotoneOn f hQ_conv hDiff).2
      (gradientMonotoneOn_of_hessian_isPositive f hQ_conv hQ_open hf_C2 hHess)

/-- A twice continuously differentiable function on an open convex subset of a real Hilbert
space is convex there if and only if its Hessian quadratic form is nonnegative in every
direction at every point of the set. The Hessian is self-adjoint at each such point,
so quadratic-form nonnegativity is equivalent to operator positivity there. -/
theorem convexOn_iff_hessian_quadratic_form_nonneg
    (hQ_open : IsOpen Q) (hQ_conv : Convex ℝ Q) (hf_C2 : ContDiffOn ℝ 2 f Q) :
    ConvexOn ℝ Q f ↔ ∀ x ∈ Q, ∀ s : H, 0 ≤ inner ℝ (hessian f x s) s := by
  rw [Hessian.convexOn_iff_hessian_isPositive hQ_open hQ_conv hf_C2]
  constructor
  · intro hpos x hx s
    exact (hpos x hx).inner_nonneg_left s
  · intro hquad x hx
    exact (ContinuousLinearMap.isPositive_iff' (hessian f x)).2
      ⟨hessian_isSelfAdjoint (hf_C2.contDiffAt (hQ_open.mem_nhds hx)), hquad x hx⟩

end

namespace ConvexAnalysis

/-- The Hessian of `f` is positive definite on `dom` if it is a positive operator at every
`x ∈ dom` and its quadratic form is strictly positive in every nonzero direction there. -/
class HasPositiveDefiniteHessianOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dom : Set E) (f : E → ℝ) : Prop where
  /-- The Hessian is a positive operator at each point of the domain. -/
  isPositive {x : E} (hx : x ∈ dom) : (hessian f x).IsPositive
  /-- The Hessian quadratic form is strictly positive on every nonzero direction
  at each point of the domain. -/
  posdef {x : E} (hx : x ∈ dom) {u : E} (hu : u ≠ 0) :
    0 < inner ℝ u (hessian f x u)

end ConvexAnalysis
