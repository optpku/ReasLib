/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.DirectionalDerivative
public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.SubdifferentialBounded
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import ReasLib.Analysis.Convex.Separation
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Subdifferentials of scalar compositions and finite maxima

For real-valued convex functions on a finite-dimensional space, composition with a
convex nondecreasing scalar function differentiable at the inner value multiplies
the subdifferential by the scalar derivative. This gives the rule for nonnegative
constant multiples. The proofs use one-sided directional derivatives and their
identification with support functions of subdifferentials.

For a finite nonempty family of extended-real convex functions that avoid `⊥`,
the subdifferential of the pointwise maximum at a common interior point is the
convex hull of the union of the subdifferentials of the active branches.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

open scoped Pointwise
open SupportFunction
open Filter
open scoped Topology

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {g : ℝ → ℝ} {x : E}

private theorem directional_derivative_eq_support_subdifferential_local
    {f : E → EReal} {x d : E} (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    directional_derivative f x d = support_function (∂f(x)) (Module.Dual.eval ℝ E d) := by
  -- Local instance justification (proof-local temporary data): derive properness only for this support-function proof.
  letI : IsProperExtendedRealFunction f :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain (f := f) (x := x) hconvex hx
  have hx_effective : x ∈ interior (effective_domain f) :=
    interior_mono (fun _ hz ↦ hz.1) hx
  symm
  refine support_function_eq_of_isGreatest_image (∂f(x)) (Module.Dual.eval ℝ E d) ?_
  simpa [Module.Dual.eval_apply] using
    directional_derivative_isGreatest_subgradient_pairings_at_interior_point
      hconvex hx_effective

/-- Coercing an everywhere-finite real convex function to `EReal` preserves convexity. -/
lemma is_convexFunction_coe_of_convexOn
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    is_convex_function (fun y ↦ (f y : EReal)) := by
  -- Rewrite the everywhere-finite `EReal` function through its real-valued `ConvexOn` owner.
  refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
  · intro y hy
    simp
  · simpa [effective_domain] using hf

/-- The continuous representative of an algebraic dual functional evaluates by the original pairing. -/
lemma toContinuousLinearMap_apply_eq_eval
    (φ : Module.Dual ℝ E) (d : E) :
    ContinuousLinearMap.apply ℝ ℝ d (LinearMap.toContinuousLinearMap φ) = φ d :=
  rfl

/-- For a convex real function, the directional derivative of a differentiable scalar composition is scaled by the scalar derivative. -/
lemma directional_derivative_comp_eq_smul
    (hf : ConvexOn ℝ Set.univ f) (hg_diff : DifferentiableAt ℝ g (f x))
    (d : E) :
    directional_derivative (fun y ↦ ((g (f y)) : EReal)) x d =
      ((deriv g (f x) : ℝ) : EReal) * directional_derivative (fun y ↦ (f y : EReal)) x d := by
  let fEReal : E → EReal := fun y ↦ (f y : EReal)
  let lineF : ℝ → ℝ := fun t ↦ f (x + t • d)
  let lineH : ℝ → ℝ := fun t ↦ g (lineF t)
  have hconvex : is_convex_function fEReal :=
    is_convexFunction_coe_of_convexOn hf
  have hx : x ∈ interior (finite_domain fEReal) := by
    simp [fEReal, finite_domain, effective_domain]
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      (f := fEReal) (x := x) (d := d) hconvex hx with ⟨ℓ, hℓ⟩
  have hlineF_tendsto :
      Tendsto (fun t : ℝ ↦ (lineF t - lineF 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) := by
    -- The Chapter 3 right-quotient bridge identifies the ray restriction with the directional
    -- derivative witness.
    simpa [lineF, fEReal] using
      tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f := fEReal) (x := x) hx hℓ
  have hlineF :
      HasDerivWithinAt lineF ℓ (Set.Ioi (0 : ℝ)) 0 := by
    -- Repackage the right-hand quotient limit as a `HasDerivWithinAt` statement on `Ioi 0`.
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi (0 : ℝ))]
    refine hlineF_tendsto.congr' ?_
    filter_upwards with t
    simpa using (slope_def_field lineF 0 t).symm
  have hlineH :
      HasDerivWithinAt lineH (deriv g (f x) * ℓ) (Set.Ioi (0 : ℝ)) 0 := by
    -- Apply the one-dimensional chain rule at the ray restriction.
    have hg_hasDeriv :
        HasDerivAt g (deriv g (f x)) (lineF 0) := by
      simpa [lineF] using hg_diff.hasDerivAt
    simpa [lineH, lineF] using! hg_hasDeriv.comp_hasDerivWithinAt (x := 0) hlineF
  have hlineH_tendsto :
      Tendsto (fun t : ℝ ↦ (lineH t - lineH 0) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv g (f x) * ℓ)) := by
    -- Convert the derivative statement back to the right-hand quotient used by
    -- `has_directional_derivative_at`.
    have hlineH_slope :
        Tendsto (slope lineH 0) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g (f x) * ℓ)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (f := lineH) (s := Set.Ioi (0 : ℝ)) (x := 0)
        (by simp)).1 hlineH
    refine hlineH_slope.congr' ?_
    filter_upwards with t
    simpa using slope_def_field lineH 0 t
  have hcomp :
      has_directional_derivative_at (fun y ↦ ((g (f y)) : EReal)) x d
        (((deriv g (f x) * ℓ : ℝ)) : EReal) := by
    -- The real right quotient is the `EReal` directional quotient because both endpoint values are
    -- finite along the whole ray.
    refine (EReal.tendsto_coe.2 hlineH_tendsto).congr' ?_
    filter_upwards with t
    simp [lineH, lineF, EReal.coe_sub, EReal.coe_div]
  -- Close by identifying both directional derivatives with their finite real representatives.
  calc
    directional_derivative (fun y ↦ ((g (f y)) : EReal)) x d =
        (((deriv g (f x) * ℓ : ℝ)) : EReal) := by
      exact directional_derivative_eq_of_has_directional_derivative_at hcomp
    _ = ((deriv g (f x) : ℝ) : EReal) * directional_derivative (fun y ↦ (f y : EReal)) x d := by
      rw [directional_derivative_eq_of_has_directional_derivative_at hℓ, EReal.coe_mul]

/-- The support function of a real-valued convex subdifferential at a point equals the corresponding directional derivative. -/
lemma support_function_subdifferentialAt_eq_directional_derivative
    (hf : ConvexOn ℝ Set.univ f) (x : E) (d : E) :
    support_function (subdifferentialAt f x) (ContinuousLinearMap.apply ℝ ℝ d) =
      directional_derivative (fun y ↦ (f y : EReal)) x d := by
  let fEReal : E → EReal := fun y ↦ (f y : EReal)
  have hconvex : is_convex_function fEReal :=
    is_convexFunction_coe_of_convexOn hf
  have hx : x ∈ interior (finite_domain fEReal) := by
    simp [fEReal, finite_domain, effective_domain]
  -- First rewrite the strong-dual support function back to the owner algebraic-dual set.
  have hbridge :
      support_function (subdifferentialAt f x) (ContinuousLinearMap.apply ℝ ℝ d) =
        support_function (subdifferential fEReal x) (Module.Dual.eval ℝ E d) := by
    rw [subdifferentialAt, strongDualSubdifferential_eq_image_subdifferential]
    rw [support_function_apply, support_function_apply]
    congr 1
    ext z
    constructor
    · rintro ⟨ψ, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨φ, hφ, by simp [Module.Dual.eval_apply]⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨LinearMap.toContinuousLinearMap φ, ⟨φ, hφ, rfl⟩, by simp [Module.Dual.eval_apply]⟩
  -- Then apply the owner max formula from Proposition 3.10.
  calc
    support_function (subdifferentialAt f x) (ContinuousLinearMap.apply ℝ ℝ d) =
        support_function (subdifferential fEReal x) (Module.Dual.eval ℝ E d) := hbridge
    _ = directional_derivative fEReal x d := by
      symm
      simpa [fEReal] using
        directional_derivative_eq_support_subdifferential_local
          (f := fEReal) (x := x) (d := d) hconvex hx

/-- In finite dimensions, every continuous functional on the strong dual is evaluation at a point. -/
lemma continuousLinearFunctionalOnStrongDual_eq_evalAtPoint
    (Λ : StrongDual ℝ (StrongDual ℝ E)) :
    ∃ d : E, Λ = ContinuousLinearMap.apply ℝ ℝ d := by
  let e : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  let Λ₀ : Module.Dual ℝ (Module.Dual ℝ E) := Λ.toLinearMap.comp e.toLinearMap
  refine ⟨(Module.evalEquiv ℝ E).symm Λ₀, ?_⟩
  ext ψ
  let φ : Module.Dual ℝ E := e.symm ψ
  have hψ : e φ = ψ := by
    simp [φ]
  -- Normalize `ψ` through the algebraic-dual equivalence and then use reflexivity of `E`.
  calc
    Λ ψ = Λ (e φ) := by rw [hψ]
    _ = Λ₀ φ := rfl
    _ = φ ((Module.evalEquiv ℝ E).symm Λ₀) := by
      simpa [Λ₀] using
        (Module.apply_evalEquiv_symm_apply (R := ℝ) (M := E) φ Λ₀).symm
    _ = (e φ) ((Module.evalEquiv ℝ E).symm Λ₀) := by
      simp [e]
    _ = ψ ((Module.evalEquiv ℝ E).symm Λ₀) := by rw [hψ]
    _ = ContinuousLinearMap.apply ℝ ℝ ((Module.evalEquiv ℝ E).symm Λ₀) ψ := rfl

/-- The strong-dual subdifferential of an everywhere-finite convex function is compact in finite dimensions. -/
lemma isCompact_subdifferentialAt_of_convexOn
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    IsCompact (subdifferentialAt f x) := by
  let fEReal : E → EReal := fun y ↦ (f y : EReal)
  have hconvex : is_convex_function fEReal :=
    is_convexFunction_coe_of_convexOn hf
  have hx : x ∈ interior (effective_domain fEReal) := by
    simp [fEReal, effective_domain]
  have hbounded : Bornology.IsBounded (subdifferentialAt f x) := by
    simpa [subdifferentialAt, fEReal, effective_domain] using
      subdifferential_bounded_at_interior_point
        (f := fEReal) (x := x) (fun y hy ↦ by simp [fEReal])
        hconvex hx
  rcases hbounded.subset_closedBall (0 : StrongDual ℝ E) with ⟨R, hR⟩
  -- Finite-dimensional normed spaces are proper, so closed balls are compact.
  exact (isCompact_closedBall (0 : StrongDual ℝ E) R).of_isClosed_subset
    (isClosed_subdifferential fEReal x) hR

/-- Compact convex subsets of the strong dual are determined by their support functions on point evaluations. -/
lemma eq_of_supportFunction_eq_forall_evalPoint
    {A B : Set (StrongDual ℝ E)} (hA_nonempty : A.Nonempty) (hA_compact : IsCompact A)
    (hA_convex : Convex ℝ A) (hB_nonempty : B.Nonempty) (hB_compact : IsCompact B)
    (hB_convex : Convex ℝ B)
    (hσ : ∀ d : E,
      support_function A (ContinuousLinearMap.apply ℝ ℝ d) =
        support_function B (ContinuousLinearMap.apply ℝ ℝ d)) :
    A = B := by
  have hσ' :
      ∀ l : StrongDual ℝ (StrongDual ℝ E), support_function A l = support_function B l := by
    intro l
    rcases continuousLinearFunctionalOnStrongDual_eq_evalAtPoint l with ⟨d, rfl⟩
    exact hσ d
  apply Set.Subset.antisymm
  · intro z hz
    have hz_halfspaces :
        z ∈ ⋂ l : StrongDual ℝ (StrongDual ℝ E), {w | ∃ y ∈ B, l w ≤ l y} := by
      rw [Set.mem_iInter]
      intro l
      -- Maximize `l` on the compact target set `B` and compare through the support functions.
      obtain ⟨y, hyB, hymax⟩ :=
        hB_compact.exists_isMaxOn hB_nonempty l.continuous.continuousOn
      have hmax_support :
          support_function B l = (l y : EReal) := by
        refine support_function_eq_of_isGreatest_image B l ?_
        refine ⟨⟨y, hyB, rfl⟩, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hwy : l w ≤ l y := hymax hw
        exact (show ((l w : ℝ) : EReal) ≤ ((l y : ℝ) : EReal) from by exact_mod_cast hwy)
      have hzy :
          (l z : EReal) ≤ (l y : EReal) := by
        calc
          (l z : EReal) ≤ support_function A l := le_support_function_of_mem hz l
          _ = support_function B l := hσ' l
          _ = (l y : EReal) := hmax_support
      exact ⟨y, hyB, EReal.coe_le_coe_iff.mp hzy⟩
    simpa [iInter_halfSpaces_eq hB_convex hB_compact.isClosed] using hz_halfspaces
  · intro z hz
    have hz_halfspaces :
        z ∈ ⋂ l : StrongDual ℝ (StrongDual ℝ E), {w | ∃ y ∈ A, l w ≤ l y} := by
      rw [Set.mem_iInter]
      intro l
      -- Repeat the same argument with `A` and `B` swapped.
      obtain ⟨y, hyA, hymax⟩ :=
        hA_compact.exists_isMaxOn hA_nonempty l.continuous.continuousOn
      have hmax_support :
          support_function A l = (l y : EReal) := by
        refine support_function_eq_of_isGreatest_image A l ?_
        refine ⟨⟨y, hyA, rfl⟩, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hwy : l w ≤ l y := hymax hw
        exact (show ((l w : ℝ) : EReal) ≤ ((l y : ℝ) : EReal) from by exact_mod_cast hwy)
      have hzy :
          (l z : EReal) ≤ (l y : EReal) := by
        calc
          (l z : EReal) ≤ support_function B l := le_support_function_of_mem hz l
          _ = support_function A l := (hσ' l).symm
          _ = (l y : EReal) := hmax_support
      exact ⟨y, hyA, EReal.coe_le_coe_iff.mp hzy⟩
    simpa [iInter_halfSpaces_eq hA_convex hA_compact.isClosed] using hz_halfspaces

/-- The subdifferential of a convex monotone differentiable scalar composition is the derivative scalar multiple of the original subdifferential. -/
theorem subdifferentialAt_comp_eq_smul_subdifferentialAt
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hg_mono : Monotone g)
    (hg_diff : DifferentiableAt ℝ g (f x)) :
    subdifferentialAt (g ∘ f) x = (deriv g (f x)) • subdifferentialAt f x := by
  let a : ℝ := deriv g (f x)
  have ha : 0 ≤ a := hg_mono.deriv_nonneg
  have hcomp_convex : ConvexOn ℝ Set.univ (g ∘ f) := by
    -- Convexity of the composition is the source proof's ambient invariant.
    refine ⟨convex_univ, ?_⟩
    intro y hy z hz a' b' ha' hb' hab'
    have hf_le : f (a' • y + b' • z) ≤ a' * f y + b' * f z := by
      simpa [smul_eq_mul] using hf.2 hy hz ha' hb' hab'
    have hg_le : g (a' * f y + b' * f z) ≤ a' * g (f y) + b' * g (f z) := by
      simpa [smul_eq_mul] using hg.2 (by simp) (by simp) ha' hb' hab'
    exact (hg_mono hf_le).trans hg_le
  have hσ :
      ∀ d : E,
        support_function (subdifferentialAt (g ∘ f) x) (ContinuousLinearMap.apply ℝ ℝ d) =
          support_function (a • subdifferentialAt f x) (ContinuousLinearMap.apply ℝ ℝ d) := by
    intro d
    -- Compare the two support functions through directional derivatives and positive homogeneity.
    calc
      support_function (subdifferentialAt (g ∘ f) x) (ContinuousLinearMap.apply ℝ ℝ d) =
          directional_derivative (fun y ↦ ((g (f y)) : EReal)) x d := by
        simpa [Function.comp] using
          support_function_subdifferentialAt_eq_directional_derivative
            (f := g ∘ f) hcomp_convex x d
      _ = ((a : ℝ) : EReal) * directional_derivative (fun y ↦ (f y : EReal)) x d := by
        simpa [a, Function.comp] using directional_derivative_comp_eq_smul hf hg_diff d
      _ = ((a : EReal)) * support_function (subdifferentialAt f x)
            (ContinuousLinearMap.apply ℝ ℝ d) := by
        rw [support_function_subdifferentialAt_eq_directional_derivative (f := f) hf x d]
      _ = support_function (a • subdifferentialAt f x) (ContinuousLinearMap.apply ℝ ℝ d) := by
        symm
        simpa [a, Pi.smul_apply, smul_eq_mul] using
          congrArg
            (fun σ : Module.Dual ℝ (StrongDual ℝ E) → EReal ↦
              σ (ContinuousLinearMap.apply ℝ ℝ d))
            (support_function_smul_set_eq_smul
              (C := subdifferentialAt f x)
              (subdifferentialAt_nonempty_of_convexOn hf x) ha)
  have hA_nonempty : (subdifferentialAt (g ∘ f) x).Nonempty :=
    subdifferentialAt_nonempty_of_convexOn hcomp_convex x
  have hB_nonempty : (a • subdifferentialAt f x).Nonempty := by
    rcases subdifferentialAt_nonempty_of_convexOn hf x with ⟨φ, hφ⟩
    exact ⟨a • φ, Set.smul_mem_smul_set hφ⟩
  have hA_compact : IsCompact (subdifferentialAt (g ∘ f) x) :=
    isCompact_subdifferentialAt_of_convexOn hcomp_convex x
  have hB_compact : IsCompact (a • subdifferentialAt f x) := by
    -- Scalar multiplication sends compact sets to compact sets.
    simpa [Set.image_smul] using
      (isCompact_subdifferentialAt_of_convexOn hf x).image
        ((continuous_const : Continuous (fun _ : StrongDual ℝ E ↦ a)).smul continuous_id)
  -- The support functions agree on all evaluation functionals, so compact convexity forces
  -- equality of the two strong-dual subdifferentials.
  exact eq_of_supportFunction_eq_forall_evalPoint
    hA_nonempty hA_compact
    (convex_strongDualSubdifferential (fun y ↦ ((g (f y)) : EReal)) x)
    hB_nonempty hB_compact
    ((convex_strongDualSubdifferential (fun y ↦ (f y : EReal)) x).smul a)
    hσ

/-- For a nonnegative scalar, the subdifferential of a scaled convex function is the corresponding scalar multiple of the subdifferential. -/
theorem subdifferentialAt_const_mul_eq_smul_subdifferentialAt
    (a : ℝ) (ha : 0 ≤ a) (hf : ConvexOn ℝ Set.univ f) :
    subdifferentialAt (fun y ↦ a * f y) x = a • subdifferentialAt f x := by
  have hderiv : deriv (fun t : ℝ ↦ a * t) (f x) = a := by
    simpa [one_mul] using
      (deriv_const_mul a (differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ ↦ t) (f x)))
  simpa [Function.comp, hderiv] using!
    (subdifferentialAt_comp_eq_smul_subdifferentialAt
      hf ((convexOn_id convex_univ).smul ha)
      (monotone_mul_left_of_nonneg ha)
      ((differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ ↦ t) (f x)).const_mul a))


universe v

section

variable {ι : Type v} [Finite ι] [Nonempty ι]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A finite pointwise supremum of functions avoiding `⊥` also avoids `⊥`. -/
private lemma pointwiseSup_ne_bot
    (f : ι → E → EReal)
    (h_ne_bot : ∀ i : ι, ∀ y : E, f i y ≠ ⊥) :
    ∀ y : E, (⨆ i : ι, f i y) ≠ ⊥ := by
  intro y hsup
  rcases ‹Nonempty ι› with ⟨i₀⟩
  have hle : f i₀ y ≤ ⨆ i : ι, f i y :=
    Finite.le_ciSup_of_le i₀ le_rfl
  have hbot : f i₀ y = ⊥ := le_bot_iff.mp (hsup ▸ hle)
  exact h_ne_bot i₀ y hbot

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A point in the interior of every branch effective domain lies in the interior of the finite pointwise supremum effective domain. -/
private lemma pointwiseSup_memInterior_effectiveDomain
    (f : ι → E → EReal) (x : E)
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i))) :
    x ∈ interior (effective_domain fun y ↦ ⨆ i : ι, f i y) := by
  let U : Set E := ⋂ i : ι, interior (effective_domain (f i))
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun _ ↦ isOpen_interior
  have hUx : x ∈ U := hx
  refine mem_interior_iff_mem_nhds.2 <| Filter.mem_of_superset (hU_open.mem_nhds hUx) ?_
  intro y hy
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, f i y = ⨆ j : ι, f j y := by
    simpa using (exists_eq_ciSup_of_finite (f := fun i : ι ↦ f i y))
  have hyi : y ∈ effective_domain (f i₀) :=
    interior_subset ((Set.mem_iInter.mp hy) i₀)
  simpa [effective_domain, hi₀] using hyi

/-- The strong-dual subdifferential at an interior point of a convex function is compact. -/
private lemma isCompact_strongDualSubdifferential_at_interior_point
    (f : E → EReal) (x : E)
    (h_ne_bot : ∀ y : E, f y ≠ ⊥)
    (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    IsCompact (∂ₛ f(x)) := by
  -- Combine the existing closedness theorem with the interior-point boundedness theorem.
  have hbounded : Bornology.IsBounded (∂ₛ f(x)) := by
    simpa using
      subdifferential_bounded_at_interior_point
        (f := f) (x := x) (h_ne_bot := fun y _ ↦ h_ne_bot y) hconvex hx
  rcases hbounded.subset_closedBall (0 : StrongDual ℝ E) with ⟨R, hR⟩
  exact (isCompact_closedBall (0 : StrongDual ℝ E) R).of_isClosed_subset
    (isClosed_subdifferential f x) hR

omit [Nonempty ι] in
/-- The convex hull of finitely many active strong-dual branch subdifferentials is compact. -/
private lemma isCompact_convexHull_iUnion_active_strongDualSubdifferential
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i : ι, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i : ι, is_convex_function (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i))) :
    IsCompact
      (convexHull ℝ
        (⋃ i : {i : ι // f i x = ⨆ j : ι, f j x}, ∂ₛ (f i.1)(x))) := by
  classical
  let active : Type v := {i : ι // f i x = ⨆ j : ι, f j x}
  -- Local instance justification (proof-local temporary data): the finite active subtype needs a Fintype enumeration for the standard simplex and finite weighted sums below; this instance is confined to the proof and leaves the public Finite ι assumption unchanged.
  letI : Fintype active := Fintype.ofFinite active
  let A : active → Set (StrongDual ℝ E) := fun i ↦ ∂ₛ (f i.1)(x)
  let C : Set (StrongDual ℝ E) :=
    {g | ∃ l : standardSimplex ℝ active, ∃ z : active → StrongDual ℝ E,
        (∀ i, z i ∈ A i) ∧ ∑ i, (l : active → ℝ) i • z i = g}
  -- Each active branch contributes a compact strong-dual subdifferential.
  have hbranch_compact : ∀ i : active, IsCompact (A i) := by
    intro i
    simpa [A] using
      isCompact_strongDualSubdifferential_at_interior_point
        (f := f i.1) (x := x) (h_ne_bot := h_ne_bot i.1) (hconvex := hconvex i.1)
        (hx := (Set.mem_iInter.mp hx) i.1)
  have hbranch_nonempty : ∀ i : active, (A i).Nonempty := by
    intro i
    rcases
        subdifferential_nonempty_at_interior_point (f i.1) x
          (hconvex i.1) ((Set.mem_iInter.mp hx) i.1) with
      ⟨g, hg⟩
    refine ⟨LinearMap.toContinuousLinearMap g, ?_⟩
    simpa [A, strongDualSubdifferential_eq_image_subdifferential] using
      show LinearMap.toContinuousLinearMap g ∈ ∂ₛ (f i.1)(x) from by
        rw [strongDualSubdifferential_eq_image_subdifferential]
        exact ⟨g, hg, rfl⟩
  have hbranch_convex : ∀ i : active, Convex ℝ (A i) := by
    intro i
    simpa [A] using convex_strongDualSubdifferential (f i.1) x
  choose base hbase using hbranch_nonempty
  let weightedSum : (active → ℝ) × (active → StrongDual ℝ E) → StrongDual ℝ E :=
    fun p ↦ ∑ i, p.1 i • p.2 i
  let D : Set ((active → ℝ) × (active → StrongDual ℝ E)) :=
    standardSimplex ℝ active ×ˢ Set.univ.pi A
  have hD_compact : IsCompact D := by
    -- The simplex factor and the finite product of branch compact sets are both compact.
    exact (isCompact_standardSimplex ℝ active).prod <| isCompact_univ_pi hbranch_compact
  have hweightedSum_cont : Continuous weightedSum := by
    -- The weighted sum map is continuous because it is a finite sum of coordinatewise smul maps.
    unfold weightedSum
    fun_prop
  have hC_image : C = weightedSum '' D := by
    -- Rewrite the existential description of `C` as the image of the compact simplex/product model.
    ext g
    constructor
    · rintro ⟨l, z, hz, rfl⟩
      refine ⟨(l, z), ?_, rfl⟩
      constructor
      · exact l.2
      · simpa [Set.mem_pi] using hz
    · rintro ⟨⟨l, z⟩, hzD, rfl⟩
      rcases hzD with ⟨hl, hz⟩
      refine ⟨⟨l, hl⟩, z, ?_, rfl⟩
      simpa [Set.mem_pi] using hz
  have hC_compact : IsCompact C := by
    -- Compactness is inherited from the compact model through the continuous weighted-sum map.
    rw [hC_image]
    exact hD_compact.image hweightedSum_cont
  have hC_subset :
      C ⊆ convexHull ℝ (⋃ i : active, A i) := by
    intro g hg
    rcases hg with ⟨l, z, hz, rfl⟩
    -- Any simplex-weighted active selection is a convex combination of points in the active union.
    refine mem_convexHull_of_exists_fintype (w := fun i ↦ (l : active → ℝ) i) (z := z) ?_ ?_ ?_ rfl
    · intro i
      exact standardSimplex.zero_le l i
    · exact standardSimplex.sum_eq_one l
    · intro i
      exact Set.mem_iUnion.2 ⟨i, hz i⟩
  have hunion_subset :
      (⋃ i : active, A i) ⊆ C := by
    intro g hg
    rcases Set.mem_iUnion.1 hg with ⟨i, hgi⟩
    let z : active → StrongDual ℝ E := fun j ↦ if j = i then g else base j
    -- Embed an active branch element using the simplex vertex concentrated at that branch.
    refine ⟨standardSimplex.vertex i, z, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · simpa [z, hji] using hgi
      · simpa [z, hji] using hbase j
    · calc
        ∑ j, ((standardSimplex.vertex i : active → ℝ) j) • z j = z i := by
          simp [standardSimplex.vertex]
        _ = g := by
          simp [z]
  have hC_convex : Convex ℝ C := by
    intro g hg h hh a b ha hb hab
    rcases hg with ⟨l, z, hz, rfl⟩
    rcases hh with ⟨μ, w, hw, rfl⟩
    let ν : standardSimplex ℝ active :=
      ⟨a • (l : active → ℝ) + b • (μ : active → ℝ),
        (convex_standardSimplex ℝ active) l.2 μ.2 ha hb hab⟩
    have hu :
        ∀ i : active,
          ∃ u ∈ A i,
            ((ν : active → ℝ) i) • u =
              (a * (l : active → ℝ) i) • z i + (b * (μ : active → ℝ) i) • w i := by
      intro i
      refine
        (hbranch_convex i).exists_mem_add_smul_eq (hz i) (hw i)
          (mul_nonneg ha <| standardSimplex.zero_le l i)
          (mul_nonneg hb <| standardSimplex.zero_le μ i)
    choose u hu_mem hu_eq using hu
    refine ⟨ν, u, hu_mem, ?_⟩
    -- Combine the branchwise convexity identities into one global convexity witness for `C`.
    calc
      ∑ i, ((ν : active → ℝ) i) • u i
          = ∑ i, ((a * (l : active → ℝ) i) • z i + (b * (μ : active → ℝ) i) • w i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              simpa [ν] using hu_eq i
      _ = (∑ i, (a * (l : active → ℝ) i) • z i) + ∑ i, (b * (μ : active → ℝ) i) • w i := by
            rw [Finset.sum_add_distrib]
      _ = a • (∑ i, (l : active → ℝ) i • z i) + b • ∑ i, (μ : active → ℝ) i • w i := by
            simp_rw [mul_smul]
            rw [← Finset.smul_sum, ← Finset.smul_sum]
      _ = a • (∑ i, (l : active → ℝ) i • z i) + b • (∑ i, (μ : active → ℝ) i • w i) := by
            rfl
  have hconvexHull_subset :
      convexHull ℝ (⋃ i : active, A i) ⊆ C :=
    convexHull_min hunion_subset hC_convex
  have hC_eq : C = convexHull ℝ (⋃ i : active, A i) := by
    exact Set.Subset.antisymm hC_subset hconvexHull_subset
  -- Route correction: use the compact simplex/product model `C`, then identify it with the target
  -- convex hull via containment and convexity instead of expanding generic convex-hull witnesses.
  rw [← hC_eq]
  exact hC_compact

namespace subdifferential

-- Proof sketch: combine the max-directional-derivative formula for the indexed supremum
-- `fun y ↦ ⨆ i, f i y` with the support-function description of subdifferentials at interior
-- points. The right-hand side is the convex hull of the union of the active subdifferentials over
-- the canonical active-index subtype, and equality of support functions of the two nonempty
-- compact convex sets then identifies the sets themselves.
/-- For a finite nonempty family of convex functions avoiding `⊥`, the subdifferential of their
pointwise supremum at a common interior point is the convex hull of the active branch subdifferentials. -/
theorem iSup_eq_convexHull_active
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i : ι, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i : ι, is_convex_function (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i))) :
    ∂ (fun y ↦ ⨆ i : ι, f i y)(x) =
      convexHull ℝ (⋃ i : {i : ι // f i x = ⨆ j : ι, f j x}, ∂ (f i)(x)) :=
  by
    let F : E → EReal := fun y ↦ ⨆ i : ι, f i y
    let active : Type v := {i : ι // f i x = F x}
    let e : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
    have hconvexF : is_convex_function F := by
      -- The ambient pointwise supremum stays convex because each branch is convex.
      simpa [F] using is_convex_function_iSup hconvex
    have hxFinite :
        x ∈ ⋂ i : ι, interior (finite_domain (f i)) := by
      -- Each branch avoids `⊥`, so its finite and effective domains agree.
      rw [Set.mem_iInter]
      intro i
      have hxi : x ∈ interior (effective_domain (f i)) := (Set.mem_iInter.mp hx) i
      simpa [finite_domain_eq_effective_domain (h_ne_bot i)] using hxi
    have hF_ne_bot : ∀ y : E, F y ≠ ⊥ := by
      -- The finite pointwise supremum inherits the no-`⊥` property from any chosen branch.
      simpa [F] using pointwiseSup_ne_bot f h_ne_bot
    have hxF_effective : x ∈ interior (effective_domain F) :=
      pointwiseSup_memInterior_effectiveDomain f x hx
    have hxF_finite : x ∈ interior (finite_domain F) := by
      simpa [finite_domain_eq_effective_domain hF_ne_bot] using hxF_effective
    have hactive_nonempty : Nonempty active := by
      obtain ⟨i₀, hi₀⟩ : ∃ i : ι, f i x = F x := by
        simpa [F] using (exists_eq_ciSup_of_finite (f := fun i : ι ↦ f i x))
      exact ⟨⟨i₀, hi₀⟩⟩
    have hA_nonempty : (∂ₛ F(x)).Nonempty := by
      rcases subdifferential_nonempty_at_interior_point F x hconvexF hxF_effective with ⟨g, hg⟩
      refine ⟨LinearMap.toContinuousLinearMap g, ?_⟩
      rw [strongDualSubdifferential_eq_image_subdifferential]
      exact ⟨g, hg, rfl⟩
    have hA_compact : IsCompact (∂ₛ F(x)) :=
      isCompact_strongDualSubdifferential_at_interior_point F x hF_ne_bot hconvexF hxF_effective
    have hA_convex : Convex ℝ (∂ₛ F(x)) :=
      convex_strongDualSubdifferential F x
    have hB_nonempty :
        (convexHull ℝ (⋃ i : active, ∂ₛ (f i.1)(x))).Nonempty := by
      rcases hactive_nonempty with ⟨i₀⟩
      rcases
          subdifferential_nonempty_at_interior_point (f i₀.1) x
            (hconvex i₀.1) ((Set.mem_iInter.mp hx) i₀.1) with
        ⟨g, hg⟩
      have hg_strong : LinearMap.toContinuousLinearMap g ∈ ∂ₛ (f i₀.1)(x) := by
        rw [strongDualSubdifferential_eq_image_subdifferential]
        exact ⟨g, hg, rfl⟩
      exact
        convexHull_nonempty_iff.2
          ⟨LinearMap.toContinuousLinearMap g, Set.mem_iUnion.2 ⟨i₀, hg_strong⟩⟩
    have hB_compact :
        IsCompact (convexHull ℝ (⋃ i : active, ∂ₛ (f i.1)(x))) :=
      isCompact_convexHull_iUnion_active_strongDualSubdifferential
        f x h_ne_bot hconvex hx
    have hB_convex : Convex ℝ (convexHull ℝ (⋃ i : active, ∂ₛ (f i.1)(x))) :=
      convex_convexHull ℝ _
    have hσ :
        ∀ d : E,
          support_function (∂ₛ F(x)) (ContinuousLinearMap.apply ℝ ℝ d) =
            support_function
              (convexHull ℝ (⋃ i : active, ∂ₛ (f i.1)(x)))
              (ContinuousLinearMap.apply ℝ ℝ d) := by
      intro d
      have hdir :
          ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal) := by
        intro i
        exact
          exists_real_has_directional_derivative_at_of_convex_interior_point
            (f := f i) (x := x) (d := d) (hconvex i) ((Set.mem_iInter.mp hxFinite) i)
      -- Compare both support functions through the Chapter 3 directional-derivative formulas.
      calc
        support_function (∂ₛ F(x)) (ContinuousLinearMap.apply ℝ ℝ d)
            = support_function (∂ F(x)) (Module.Dual.eval ℝ E d) := by
                rw [strongDualSubdifferential_eq_image_subdifferential]
                exact SupportFunction.support_function_image
                  (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
                  (∂ F(x)) (ContinuousLinearMap.apply ℝ ℝ d)
        _ = directional_derivative F x d := by
          symm
          simpa [F] using
            directional_derivative_eq_support_subdifferential_local
              (f := F) (x := x) (d := d) hconvexF hxF_finite
        _ = ⨆ i : active, directional_derivative (f i.1) x d := by
          simpa [F, active] using
            directional_derivative_iSup_eq_iSup_active_indices
              (f := f) (x := x) (d := d) hxFinite hdir
        _ = ⨆ i : active,
              support_function (∂ₛ (f i.1)(x)) (ContinuousLinearMap.apply ℝ ℝ d) := by
          refine iSup_congr fun i ↦ ?_
          calc
            directional_derivative (f i.1) x d
                = support_function (∂ (f i.1)(x)) (Module.Dual.eval ℝ E d) := by
                    have hxi_finite : x ∈ interior (finite_domain (f i.1)) := by
                      simpa [finite_domain_eq_effective_domain (h_ne_bot i.1)] using
                        ((Set.mem_iInter.mp hx) i.1)
                    simpa using
                      directional_derivative_eq_support_subdifferential_local
                        (f := f i.1) (x := x) (d := d) (hconvex i.1) hxi_finite
            _ = support_function (∂ₛ (f i.1)(x)) (ContinuousLinearMap.apply ℝ ℝ d) := by
              rw [strongDualSubdifferential_eq_image_subdifferential]
              symm
              exact SupportFunction.support_function_image
                (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
                (∂ (f i.1)(x)) (ContinuousLinearMap.apply ℝ ℝ d)
        _ = support_function (⋃ i : active, ∂ₛ (f i.1)(x)) (ContinuousLinearMap.apply ℝ ℝ d) := by
          symm
          exact SupportFunction.support_function_iUnion_apply
            (A := fun i : active ↦ ∂ₛ (f i.1)(x))
            (l := ContinuousLinearMap.apply ℝ ℝ d)
        _ =
            support_function
              (convexHull ℝ (⋃ i : active, ∂ₛ (f i.1)(x)))
              (ContinuousLinearMap.apply ℝ ℝ d) := by
          symm
          exact SupportFunction.support_function_convexHull_dual_apply _ _
    have hstrong :
        ∂ₛ F(x) = convexHull ℝ (⋃ i : active, ∂ₛ (f i.1)(x)) := by
      -- Route correction: compare the two strong-dual sets by support functions on evaluation
      -- functionals, then invoke the finite-dimensional separation theorem from Theorem 3.21.
      exact
        eq_of_supportFunction_eq_forall_evalPoint
          hA_nonempty hA_compact hA_convex hB_nonempty hB_compact hB_convex hσ
    have himage :
        e '' ∂ F(x) = e '' convexHull ℝ (⋃ i : active, ∂ (f i.1)(x)) := by
      -- Transport the strong-dual equality back through the canonical finite-dimensional
      -- equivalence `LinearMap.toContinuousLinearMap`.
      calc
        e '' ∂ F(x) = ∂ₛ F(x) := by
          simpa [e] using (strongDualSubdifferential_eq_image_subdifferential F x).symm
        _ = convexHull ℝ (⋃ i : active, ∂ₛ (f i.1)(x)) := hstrong
        _ = convexHull ℝ (⋃ i : active, e '' ∂ (f i.1)(x)) := by
          congr 1
          ext z
          simp [e, strongDualSubdifferential_eq_image_subdifferential]
        _ = convexHull ℝ (e '' (⋃ i : active, ∂ (f i.1)(x))) := by
          rw [← Set.image_iUnion]
        _ = e '' convexHull ℝ (⋃ i : active, ∂ (f i.1)(x)) := by
          simpa [e] using
            (LinearMap.image_convexHull
              (f := e.toLinearMap) (s := ⋃ i : active, ∂ (f i.1)(x))).symm
    have hpre := congrArg (Set.preimage e) himage
    simpa [F, e, Set.preimage_image_eq _ e.injective] using hpre

end subdifferential

@[deprecated subdifferential.iSup_eq_convexHull_active (since := "2026-10-19")]
alias subdifferential_pointwise_max_eq_convexHull_iUnion_active_subdifferential :=
  subdifferential.iSup_eq_convexHull_active


end

end
