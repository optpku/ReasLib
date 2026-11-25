module

public import ReasLib.Analysis.Calculus.Hessian.Coordinate
public import ReasLib.Analysis.Convex.Deriv

public import ReasLib.Analysis.Calculus.LineMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.SesquilinearForm.Star

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convex.GradientMonotonicity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bilinear Hessian of a convex twice continuously differentiable real-valued function on a
real inner product space is positive semidefinite at every point. -/
lemma ConvexOn.bilinearIteratedFDerivTwo_isPosSemidef
    {f : E → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : E) :
    (bilinearIteratedFDerivTwo ℝ f x).IsPosSemidef := by
  have hsymm : (bilinearIteratedFDerivTwo ℝ f x).IsSymm := by
    refine ⟨fun v w ↦ ?_⟩
    simpa [bilinearIteratedFDerivTwo] using
      (hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))).eq v w
  refine ⟨hsymm, ?_⟩
  refine ⟨fun v ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap (x - v) (x + v) t)
  have hφ : ContDiff ℝ 2 φ := by
    simpa [φ, AffineMap.lineMap_apply_module'] using
      (show ContDiff ℝ 2 (fun t : ℝ ↦ f (t • ((x + v) - (x - v)) + (x - v))) from by
        fun_prop)
  have hconvexφ : ConvexOn ℝ Set.univ φ := by
    simpa [φ] using! hconvex.comp_affineMap (AffineMap.lineMap (x - v) (x + v))
  have hmono : Monotone (deriv φ) := by
    simpa using
      (hconvexφ.monotoneOn_deriv fun t ht ↦ (hφ.differentiable (by norm_num)) t)
  have hsecondNonneg : 0 ≤ iteratedDeriv 2 φ (1 / 2 : ℝ) := by
    have hderivNonneg : 0 ≤ deriv (deriv φ) (1 / 2 : ℝ) := by
      exact ((hφ.differentiable_deriv_two (1 / 2 : ℝ)).hasDerivAt).nonneg_of_monotone hmono
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hderivNonneg
  have hscaled :
      0 ≤ 4 * bilinearIteratedFDerivTwo ℝ f x v v := by
    rw [← hf.iteratedDeriv_two_comp_centered_lineMap x v]
    simpa [φ] using hsecondNonneg
  nlinarith

/-- The bilinear Hessian of a convex twice continuously differentiable function on real Euclidean
space is positive semidefinite at every point. -/
lemma hessianBilinear_isPosSemidef
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : (EuclideanSpace ℝ (Fin n))) :
    (bilinearIteratedFDerivTwo ℝ f x).IsPosSemidef := by
  exact hconvex.bilinearIteratedFDerivTwo_isPosSemidef hf x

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
    bilinearIteratedFDerivWithinTwo_eq_iteratedFDeriv φ hG_open.uniqueDiffOn hx]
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

/-- A C² function on an open convex set C has a strictly monotone gradient on C if its
Hessian quadratic form is strictly positive on every nonzero direction at each point of C. -/
lemma gradientStrictMonotoneOn_of_hessian_inner_pos (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v) :
    GradientStrictMonotoneOn J C := by
  rw [gradientStrictMonotoneOn_iff]
  intro f₁ f₂ hf₁ hf₂ hf₁₂
  let g : ℝ → ℝ := fun t ↦ inner ℝ (gradient J (AffineMap.lineMap f₂ f₁ t)) (f₁ - f₂)
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- The segment-gradient remains differentiable all along the closed interval.
    exact (hasDerivAt_inner_gradient_lineMap J
      (hJ.contDiffAt (hOpen.mem_nhds (hC.lineMap_mem hf₂ hf₁ ht)))).continuousAt.continuousWithinAt
  have hdir : f₁ - f₂ ≠ 0 := sub_ne_zero.mpr hf₁₂
  have hgStrict : StrictMonoOn g (Set.Icc (0 : ℝ) 1) := by
    -- Strict positivity of the Hessian quadratic form gives strict growth of the segment-gradient.
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦
      inner ℝ (hessian J (AffineMap.lineMap f₂ f₁ t) (f₁ - f₂)) (f₁ - f₂))
      (convex_Icc (0 : ℝ) 1) hgCont
      ?_ ?_
    · intro t ht
      exact (hasDerivAt_inner_gradient_lineMap J
        (hJ.contDiffAt
          (hOpen.mem_nhds (hC.lineMap_mem hf₂ hf₁ (interior_subset ht))))).hasDerivWithinAt
    · intro t ht
      exact hHess _ (hC.lineMap_mem hf₂ hf₁ (interior_subset ht)) (f₁ - f₂) hdir
  have h01 : g 0 < g 1 := hgStrict (by simp) (by simp) zero_lt_one
  -- Evaluate the strict monotonicity inequality at the segment endpoints.
  simpa [g, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, inner_sub_left, sub_pos]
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

/-- A C² function J on an open convex set C is convex on C if and only if its Hessian
is positive semidefinite at every point of C. -/
theorem convexOn_iff_hessian_isPositive (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C) :
    ConvexOn ℝ C J ↔ ∀ f ∈ C, (hessian J f).IsPositive := by
  have hDiff : ∀ x ∈ C, DifferentiableAt ℝ J x := by
    intro x hx
    -- The `C²` hypothesis supplies pointwise Fréchet differentiability.
    exact (hJ.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by norm_num)
  constructor
  · -- Convexity implies Hessian positivity pointwise.
    intro hconv
    exact hessian_isPositive_of_convexOn J hC hOpen hJ hconv
  · -- Positive Hessians imply convexity via gradient monotonicity.
    intro hHess
    exact (convexOn_iff_gradientMonotoneOn J hC hDiff).2
      (gradientMonotoneOn_of_hessian_isPositive J hC hOpen hJ hHess)

/-- A C² function J on an open convex set C is convex on C if and only if its Hessian
is positive semidefinite at every interior point of C. -/
theorem convexOn_iff_hessian_isPositiveOnInterior (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C) :
    ConvexOn ℝ C J ↔ ∀ f ∈ interior C, (hessian J f).IsPositive := by
  simpa [hOpen.interior_eq] using convexOn_iff_hessian_isPositive J hC hOpen hJ

/-- A C² function J on an open convex set C is strictly convex on C if its Hessian
quadratic form is strictly positive on every nonzero direction at each point of C. -/
theorem strictConvexOn_of_hessian_inner_pos (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v) :
    StrictConvexOn ℝ C J := by
  have hDiff : ∀ x ∈ C, DifferentiableAt ℝ J x := by
    intro x hx
    -- The `C²` hypothesis supplies pointwise Fréchet differentiability.
    exact (hJ.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by norm_num)
  -- Strict positivity of the Hessian makes the gradient strictly monotone, hence `J` strictly
  -- convex by the gradient criterion.
  exact (strictConvexOn_iff_gradientStrictMonotoneOn J hC hDiff).2
    (gradientStrictMonotoneOn_of_hessian_inner_pos J hC hOpen hJ hHess)

/-- A C² function J on an open convex set C is strictly convex on C if its Hessian
quadratic form is strictly positive on every nonzero direction at each interior point of C. -/
theorem strictConvexOn_of_hessian_inner_posOnInterior (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ interior C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v) :
    StrictConvexOn ℝ C J := by
  apply strictConvexOn_of_hessian_inner_pos J hC hOpen hJ
  intro f hf v hv
  exact hHess f (by simpa [hOpen.interior_eq] using hf) v hv

end

section

open scoped Matrix Topology

/-- Convexity of a function on `C` implies convexity of its restriction
to any line segment in `C`. -/
private lemma convexOn_line_restrict {n : Nat} {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hconv : ConvexOn ℝ C f) {y z : Fin n → ℝ} {a b : ℝ}
    (hmem : ∀ t ∈ Set.Ioo a b, y + t • z ∈ C) :
    ConvexOn ℝ (Set.Ioo a b) (fun t : ℝ => f (y + t • z)) := by
  refine ⟨convex_Ioo a b, ?_⟩
  intro t ht u hu α β hα hβ hsum
  have htC : y + t • z ∈ C := hmem t ht
  have huC : y + u • z ∈ C := hmem u hu
  have hineq := hconv.2 htC huC hα hβ hsum
  have hcombo :
      α • (y + t • z) + β • (y + u • z) = y + (α * t + β * u) • z := by
    ext i
    calc
      (α • (y + t • z) + β • (y + u • z)) i =
          α * (y i + t * z i) + β * (y i + u * z i) := by
            simp [smul_add, smul_smul, mul_add, mul_assoc]
      _ = (α + β) * y i + (α * t + β * u) * z i := by ring
      _ = y i + (α * t + β * u) * z i := by simp [hsum]
      _ = (y + (α • t + β • u) • z) i := by
            simp [smul_eq_mul]
  have hineq' := hineq
  rw [hcombo] at hineq'
  simpa [smul_eq_mul] using hineq'

/-- Convexity implies positive semidefiniteness of the Hessian. -/
lemma hessian_posSemidef_of_convexOn {n : Nat} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hopen : IsOpen C)
    (hcont : ContDiffOn ℝ 2 f C) (hconv : ConvexOn ℝ C f) :
    ∀ x ∈ C, Matrix.PosSemidef (hessianMatrix f x) := by
  intro x hx
  have hsymm : (hessianMatrix f x).IsHermitian :=
    hessian_symm (hopen := hopen) (hcont := hcont) hx
  refine (Matrix.posSemidef_iff_dotProduct_mulVec (M := hessianMatrix f x)).2 ?_
  refine ⟨hsymm, ?_⟩
  intro z
  rcases exists_line_interval_subset (hopen := hopen) (x := x) (z := z) hx with ⟨ε, εpos, hmem⟩
  have hcont_line :
      ContDiffOn ℝ 2 (fun t : ℝ => f (x + t • z)) (Set.Ioo (-ε) ε) :=
    contDiffOn_line_restrict (hcont := hcont) (y := x) (z := z) (a := -ε) (b := ε) hmem
  have hconv_line :
      ConvexOn ℝ (Set.Ioo (-ε) ε) (fun t : ℝ => f (x + t • z)) :=
    convexOn_line_restrict (hconv := hconv) (y := x) (z := z) (a := -ε) (b := ε) hmem
  have hderiv2 :
      ∀ t ∈ Set.Ioo (-ε) ε,
        0 ≤ deriv (deriv (fun s : ℝ => f (x + s • z))) t :=
    (convexOn_interval_iff_second_deriv_nonneg
      (f := fun t : ℝ => f (x + t • z)) (α := -ε) (β := ε) (hcont := hcont_line)).1
      hconv_line
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
    exact ⟨by linarith, by linarith⟩
  have hnonneg : 0 ≤ deriv (deriv (fun s : ℝ => f (x + s • z))) 0 :=
    hderiv2 0 h0
  have hline_eq :
      deriv (deriv (fun s : ℝ => f (x + s • z))) 0 =
        star z ⬝ᵥ (hessianMatrix f x *ᵥ z) := by
    simpa using
      (line_second_deriv_eq_quadratic_form (hopen := hopen) (hcont := hcont)
        (y := x) (z := z) (t := 0) (ht := by simpa using hx))
  have hquad_nonneg : 0 ≤ star z ⬝ᵥ (hessianMatrix f x *ᵥ z) := by
    simpa [hline_eq] using hnonneg
  simpa using hquad_nonneg

/-- Positive semidefinite Hessian implies convexity. -/
lemma convexOn_of_hessian_posSemidef {n : Nat} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hC : Convex ℝ C) (hopen : IsOpen C)
    (hcont : ContDiffOn ℝ 2 f C)
    (hpos : ∀ x ∈ C, Matrix.PosSemidef (hessianMatrix f x)) :
    ConvexOn ℝ C f := by
  refine ⟨hC, ?_⟩
  intro x hx y hy a b ha hb hab
  set z : Fin n → ℝ := y - x
  let g : ℝ → ℝ := fun t => f (x + t • z)
  have hmem_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • z ∈ C := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hmem' : (1 - t) • x + t • y ∈ C := by
      have hsum : (1 - t) + t = 1 := by linarith
      exact hC hx hy (by linarith) ht0 hsum
    have hcombo : x + t • z = (1 - t) • x + t • y := by
      ext i
      simp [z, sub_eq_add_neg]
      ring
    simpa [hcombo] using hmem'
  have hmem_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x + t • z ∈ C := by
    intro t ht
    exact hmem_Icc t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hcont_line : ContDiffOn ℝ 2 g (Set.Ioo 0 1) :=
    contDiffOn_line_restrict (hcont := hcont) (y := x) (z := z) (a := 0) (b := 1) hmem_Ioo
  have hcont_f : ContinuousOn f C := hcont.continuousOn
  have hcont_line_map : Continuous fun t : ℝ => x + t • z := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_g : ContinuousOn g (Set.Icc 0 1) := by
    have hmaps : Set.MapsTo (fun t : ℝ => x + t • z) (Set.Icc 0 1) C := by
      intro t ht
      exact hmem_Icc t ht
    simpa [g] using! hcont_f.comp hcont_line_map.continuousOn hmaps
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
    hcont_line.differentiableOn (by decide)
  have hcont_deriv : ContDiffOn ℝ 1 (deriv g) (Set.Ioo 0 1) :=
    hcont_line.deriv_of_isOpen isOpen_Ioo (by decide)
  have hdiff_deriv : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) :=
    hcont_deriv.differentiableOn (by decide)
  have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv^[2] g t := by
    intro t ht
    have htC : x + t • z ∈ C := hmem_Ioo t ht
    have hpos_t := hpos (x + t • z) htC
    have hquad_nonneg :
        0 ≤ star z ⬝ᵥ (hessianMatrix f (x + t • z) *ᵥ z) :=
      by
        have hquad_nonneg' :
            0 ≤ z ⬝ᵥ (hessianMatrix f (x + t • z) *ᵥ z) :=
          by simpa using (Matrix.posSemidef_iff_dotProduct_mulVec
            (M := hessianMatrix f (x + t • z))).1 hpos_t |>.2 z
        simpa using hquad_nonneg'
    have hline_eq :
        deriv (deriv (fun s : ℝ => f (x + s • z))) t =
          star z ⬝ᵥ (hessianMatrix f (x + t • z) *ᵥ z) := by
      simpa [g] using
        (line_second_deriv_eq_quadratic_form (hopen := hopen) (hcont := hcont)
          (y := x) (z := z) (t := t) htC)
    have hnonneg' : 0 ≤ deriv (deriv (fun s : ℝ => f (x + s • z))) t := by
      simpa [hline_eq] using hquad_nonneg
    simpa [g] using hnonneg'
  have hconv_line : ConvexOn ℝ (Set.Icc 0 1) g :=
    convexOn_of_deriv2_nonneg (D := Set.Icc 0 1) (hD := convex_Icc 0 1)
      (hf := hcont_g) (hf' := by simpa [interior_Icc] using hdiff_g)
      (hf'' := by simpa [interior_Icc] using hdiff_deriv)
      (hf''_nonneg := by simpa [interior_Icc] using hnonneg)
  have ha' : a = 1 - b := by linarith
  have hcombo : x + b • z = (1 - b) • x + b • y := by
    ext i
    simp [z, sub_eq_add_neg]
    ring
  have hcombo' : x + b • z = a • x + b • y := by
    simpa [ha'] using hcombo
  have hxy : x + z = y := by
    ext i
    simp [z, sub_eq_add_neg]
  have hineq := hconv_line.2 (x := 0) (y := 1) (by simp) (by simp) ha hb hab
  have hineq' : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa [g, hcombo', hxy, smul_eq_mul] using hineq
  simpa [smul_eq_mul] using hineq'

/-- Let `f` be a twice continuously differentiable real-valued function on an open
convex set `C` in `ℝ^n`. Then `f` is convex on `C` iff its Hessian matrix
`Q_x = (q_ij(x))` with `q_ij(x) = ∂^2 f / ∂ ξ_i ∂ ξ_j (x)` is positive semidefinite
for every `x ∈ C`. -/
theorem convexOn_iff_hessian_posSemidef {n : Nat} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hC : Convex ℝ C) (hopen : IsOpen C)
    (hcont : ContDiffOn ℝ 2 f C) :
    ConvexOn ℝ C f ↔
      ∀ x ∈ C,
        Matrix.PosSemidef (fun i j : Fin n =>
          deriv (fun t : ℝ => deriv (fun s : ℝ =>
            f (x + s • (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) +
              t • (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)))) 0) 0) := by
  classical
  constructor
  · intro hconv x hx
    have hpos := hessian_posSemidef_of_convexOn (hopen := hopen)
      (hcont := hcont) hconv x hx
    simpa [hessianMatrix] using! hpos
  · intro hpos
    have hconv := convexOn_of_hessian_posSemidef (hC := hC) (hopen := hopen)
      (hcont := hcont) (by simpa [hessianMatrix] using! hpos)
    simpa using hconv

end
