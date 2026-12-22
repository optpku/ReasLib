/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import ReasLib.Analysis.Calculus.ClarkeDifferential.Convex
public import ReasLib.Analysis.Calculus.FDeriv.Matrix
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import ReasLib.Analysis.Calculus.ClarkeDifferential.ChainRule
import ReasLib.Analysis.Calculus.ClarkeDifferential.ContDiff
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative.ContDiff
import ReasLib.Analysis.Calculus.ContDiff.Lipschitz
import ReasLib.Analysis.Convex.Lipschitz
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.InnerProductSpace.CoordinateLipschitz
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
import ReasLib.Optimization.Optimality.NonsmoothStationarity
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Clarke derivatives of convex composite functions

For a convex real-valued outer function and a `C¹` inner map between Euclidean
spaces, the Clarke directional derivative of the composite is the maximum of
the outer subgradients evaluated on the image of the direction under the inner
derivative. In coordinates this pairs the direction with the transposed
Jacobian applied to an outer subgradient.

The first-order model is therefore nonnegative in every direction exactly
when zero belongs to the Clarke differential of the composite.
-/

public section

noncomputable section

open scoped BigOperators

variable {n m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of attained directional values `dᵀ Df(x)ᵀ lam`, where `lam` ranges over
the Euclidean subdifferential of `h` at `f x`. -/
@[expose] def compositeNonsmoothDirectionalValueSet
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {r : ℝ |
    ∃ lam : EuclideanSpace ℝ (Fin m),
      lam ∈ innerProductSubdifferentialAt h (f x) ∧
        inner ℝ d
          (WithLp.toLp 2 ((compositeNonsmoothJacobianTranspose f x).mulVec lam.ofLp)) = r}

/-- A directional value is attained by pairing `d` with the transposed Jacobian
applied to a Euclidean subgradient of `h` at `f x`. -/
@[simp] theorem mem_compositeNonsmoothDirectionalValueSet_iff
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    r ∈ compositeNonsmoothDirectionalValueSet h f x d ↔
      ∃ lam : EuclideanSpace ℝ (Fin m),
        lam ∈ innerProductSubdifferentialAt h (f x) ∧
          inner ℝ d
            (WithLp.toLp 2 ((compositeNonsmoothJacobianTranspose f x).mulVec lam.ofLp)) = r :=
  Iff.rfl

/-- A directional value is attained exactly when a continuous-dual subgradient of
`h` at `f x` takes that value on `fderiv ℝ f x d`. -/
theorem mem_compositeNonsmoothDirectionalValueSet_iff_eval_fderiv
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    r ∈ compositeNonsmoothDirectionalValueSet h f x d ↔
      ∃ ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)),
        ξ ∈ subdifferentialAt h (f x) ∧ ξ ((fderiv ℝ f x) d) = r := by
  constructor
  · intro hr
    rcases (mem_compositeNonsmoothDirectionalValueSet_iff h f x d r).mp hr with
      ⟨lam, hlam, hval⟩
    refine ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) lam, ?_, ?_⟩
    · -- Rewrite the Euclidean subgradient witness as subdifferential membership.
      exact mem_innerProductSubdifferentialAt_iff.mp hlam
    · -- Replace the matrix pairing by the canonical dual evaluation.
      simpa [compositeNonsmoothDirectionalValue_eq_subgradientEval_fderiv] using hval
  · rintro ⟨ξ, hξ, hval⟩
    refine (mem_compositeNonsmoothDirectionalValueSet_iff h f x d r).mpr ?_
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ξ, ?_, ?_⟩
    · -- Recover the Euclidean subgradient vector from the Riesz-represented functional.
      apply mem_innerProductSubdifferentialAt_iff.mpr
      rw [← InnerProductSpace.toDual_apply_eq_toDualMap_apply,
        LinearIsometryEquiv.apply_symm_apply]
      exact hξ
    · -- The canonical evaluation identity specializes back to the matrix formula.
      simpa [compositeNonsmoothDirectionalValue_eq_subgradientEval_fderiv] using hval

/-- The directional-value set is the image of the convex subdifferential of `h`
at `f x` under evaluation on `fderiv ℝ f x d`. -/
theorem compositeNonsmoothDirectionalValueSet_eq_image
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n)) :
    compositeNonsmoothDirectionalValueSet h f x d =
      (fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ ξ ((fderiv ℝ f x) d)) ''
        subdifferentialAt h (f x) := by
  ext r
  constructor
  · intro hr
    rcases
      (mem_compositeNonsmoothDirectionalValueSet_iff_eval_fderiv
        h f x d r).mp hr with ⟨ξ, hξ, hξr⟩
    exact ⟨ξ, hξ, hξr⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact
      (mem_compositeNonsmoothDirectionalValueSet_iff_eval_fderiv
        h f x d (ξ ((fderiv ℝ f x) d))).mpr ⟨ξ, hξ, rfl⟩

/-- The first-order model of `h ∘ f` at `x` in direction `d` is the real supremum
of `dᵀ Df(x)ᵀ lam` over Euclidean subgradients `lam` of `h` at `f x`. -/
@[expose] def compositeNonsmoothDF
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (compositeNonsmoothDirectionalValueSet h f x d)

/-- The first-order model equals the real supremum of the attained directional values. -/
theorem compositeNonsmoothDF_eq_sSup
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n)) :
    compositeNonsmoothDF h f x d =
      sSup (compositeNonsmoothDirectionalValueSet h f x d) :=
  rfl

/-- The first-order model is the supremum of the values of continuous-dual
subgradients of `h` at `f x` on `fderiv ℝ f x d`. -/
theorem compositeNonsmoothDF_eq_sSup_image_subdifferentialEval_fderiv
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n)) :
    compositeNonsmoothDF h f x d =
      sSup
        ((fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ ξ ((fderiv ℝ f x) d)) ''
          subdifferentialAt h (f x)) := by
  -- Normalize the supremum to the subdifferential image that the support argument uses.
  rw [compositeNonsmoothDF_eq_sSup]
  rw [compositeNonsmoothDirectionalValueSet_eq_image]

/-- When h is convex on the whole space, the directional-value set for DF(x, d)
is nonempty and bounded above. -/
private theorem compositeNonsmoothDirectionalValueSet_nonempty_bddAbove
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    (compositeNonsmoothDirectionalValueSet h f x d).Nonempty ∧
      BddAbove (compositeNonsmoothDirectionalValueSet h f x d) := by
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have hgreatest :
      IsGreatest (compositeNonsmoothDirectionalValueSet h f x d)
        (clarkeDirectionalDerivReal h (f x) ((fderiv ℝ f x) d)) := by
    rw [compositeNonsmoothDirectionalValueSet_eq_image,
      ← clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
        h (f x) h_convex h_outer_local]
    exact isGreatest_eval_clarkeDifferential h (f x) ((fderiv ℝ f x) d) h_outer_local
  exact ⟨⟨_, hgreatest.1⟩, ⟨_, hgreatest.2⟩⟩

/-- When h is convex on the whole space, DF(x, d) is the real Clarke directional
derivative of h at f x along (fderiv ℝ f x) d. -/
theorem compositeNonsmoothDF_eq_clarkeDirectionalDerivReal
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    compositeNonsmoothDF h f x d =
      clarkeDirectionalDerivReal h (f x) ((fderiv ℝ f x) d) := by
  let v : EuclideanSpace ℝ (Fin m) := (fderiv ℝ f x) d
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have hgreatest :
      IsGreatest
        (((fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ ξ v) '' subdifferentialAt h (f x)))
        (clarkeDirectionalDerivReal h (f x) v) := by
    -- Rewrite the maximizing Clarke-differential image through the convex subdifferential.
    simpa [v, clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
      h (f x) h_convex h_outer_local] using
      (isGreatest_eval_clarkeDifferential
        h (f x) v h_outer_local)
  calc
    compositeNonsmoothDF h f x d =
        sSup (((fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ ξ v) '' subdifferentialAt h (f x))) := by
          simp [v, compositeNonsmoothDF_eq_sSup_image_subdifferentialEval_fderiv]
    _ = clarkeDirectionalDerivReal h (f x) v := hgreatest.csSup_eq

/-- For a globally convex outer function, DF(x, d) is positively homogeneous in d. -/
theorem compositeNonsmoothDF_smul_nonneg
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) (h_convex : ConvexOn ℝ Set.univ h)
    {a : ℝ} (ha : 0 ≤ a) :
    compositeNonsmoothDF h f x (a • d) = a * compositeNonsmoothDF h f x d := by
  let v : EuclideanSpace ℝ (Fin m) := (fderiv ℝ f x) d
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have h_hom :
      clarkeDirectionalDerivReal h (f x) (a • v) =
        a * clarkeDirectionalDerivReal h (f x) v := by
    have h_hom_ereal :
        (((clarkeDirectionalDerivReal h (f x) (a • v) : ℝ) : EReal)) =
          ((a * clarkeDirectionalDerivReal h (f x) v : ℝ) : EReal) := by
      -- Pass positive homogeneity from the canonical Clarke owner down to its real-valued
      -- specialization.
      simpa [v, coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt h (f x) (a • v)
        h_outer_local, coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt h (f x) v
        h_outer_local] using
        (clarkeDirectionalDerivative_posHomogeneous
          (f := h) (x := f x) h_outer_local v a ha)
    exact_mod_cast h_hom_ereal
  calc
    compositeNonsmoothDF h f x (a • d)
      = clarkeDirectionalDerivReal h (f x) (a • v) := by
          simpa [v, map_smul] using
            (compositeNonsmoothDF_eq_clarkeDirectionalDerivReal h f x (a • d) h_convex)
    _ = a * clarkeDirectionalDerivReal h (f x) v := h_hom
    _ = a * compositeNonsmoothDF h f x d := by
          rw [compositeNonsmoothDF_eq_clarkeDirectionalDerivReal h f x d h_convex]

/-- For a globally convex outer function, DF(x, d) is the least upper bound of its
set of directional values at every base point x and direction d. -/
theorem compositeNonsmoothDF_isLUB
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    IsLUB (compositeNonsmoothDirectionalValueSet h f x d) (compositeNonsmoothDF h f x d) := by
  -- Bound the directional-value set so the conditionally complete supremum API applies.
  rcases compositeNonsmoothDirectionalValueSet_nonempty_bddAbove h f x d h_convex with
    ⟨h_nonempty, h_bdd⟩
  -- `DF(x, d)` is exactly the supremum of that directional-value set.
  simpa [compositeNonsmoothDF_eq_sSup] using (isLUB_csSup h_nonempty h_bdd)

/-- A convex scalar function on the whole Euclidean codomain composed with a `C¹` map
from a real normed space is locally Lipschitz at every point. -/
theorem composite_locallyLipschitzAt
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    LocallyLipschitzAt (h ∘ f) x := by
  -- Control each scalar component of the smooth inner map by `C¹` local Lipschitz regularity.
  refine locallyLipschitzAt_comp_of_components h f x ?_ ?_
  · intro i
    have h_component : ContDiff ℝ 1 (fun y : E ↦ f y i) := by
      exact ((contDiff_piLp (p := (2 : ENNReal))).1 h_contDiff) i
    exact h_component.contDiffAt.locallyLipschitzAt
  · -- The convex outer function is locally Lipschitz on the whole codomain.
    exact convexOn_univ_locallyLipschitzAt h (f x) h_convex

/-- Composing a `C¹` map `f` with the continuous linear functional `ξ` gives the
Fréchet derivative `ξ.comp (fderiv ℝ f x)` at `x`. -/
private theorem hasFDerivAt_dual_comp
    (f : E → EuclideanSpace ℝ (Fin m)) (x : E) (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)))
    (h_contDiff : ContDiff ℝ 1 f) :
    HasFDerivAt (fun y : E ↦ ξ (f y)) (ξ.comp (fderiv ℝ f x)) x := by
  -- Normalize the scalar map to the canonical composition `(fun z ↦ ξ z) ∘ f`.
  change HasFDerivAt ((fun z : EuclideanSpace ℝ (Fin m) ↦ ξ z) ∘ f) (ξ.comp (fderiv ℝ f x)) x
  -- Differentiate the outer continuous linear functional after the inner `C¹` map.
  exact (ContinuousLinearMap.hasFDerivAt ξ).comp x
    ((h_contDiff.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt)

/-- The real Clarke directional derivative of a `C¹` map `f` followed by the
continuous linear functional `ξ` is `ξ (fderiv ℝ f x d)`. -/
private theorem clarkeDirectionalDerivReal_dual_comp_eq_eval_fderiv
    (f : E → EuclideanSpace ℝ (Fin m)) (x d : E) (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)))
    (h_contDiff : ContDiff ℝ 1 f) :
    clarkeDirectionalDerivReal (fun y : E ↦ ξ (f y)) x d =
      ξ ((fderiv ℝ f x) d) := by
  have h_scalar_contDiff : ContDiff ℝ 1 (fun y : E ↦ ξ (f y)) := by
    -- Normalize to the canonical composition before applying the `ContDiff` chain rule.
    change ContDiff ℝ 1 ((fun z : EuclideanSpace ℝ (Fin m) ↦ ξ z) ∘ f)
    exact ξ.contDiff.comp h_contDiff
  have h_fderiv : fderiv ℝ (fun y : E ↦ ξ (f y)) x = ξ.comp (fderiv ℝ f x) := by
    exact (hasFDerivAt_dual_comp f x ξ h_contDiff).fderiv
  simp only [h_scalar_contDiff.contDiffAt.clarkeDirectionalDerivReal_eq_fderiv,
    h_fderiv, ContinuousLinearMap.comp_apply]

/-- For a `C¹` map `f` and a globally convex scalar function `h`, each subgradient
of `h` at `f x` evaluated on `fderiv ℝ f x d` is bounded by the real Clarke directional
derivative of `h ∘ f` at `x` along `d`. -/
theorem subdifferential_pushforward_value_le_clarkeDirectionalDerivReal_comp
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : E → EuclideanSpace ℝ (Fin m)) (x d : E)
    (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)))
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h)
    (hξ : ξ ∈ subdifferentialAt h (f x)) :
    ξ ((fderiv ℝ f x) d) ≤ clarkeDirectionalDerivReal (h ∘ f) x d := by
  let correction : E → ℝ := fun y ↦ -ξ (f y)
  let minorant : E → ℝ := fun y ↦ h (f y) + correction y
  have h_local_comp : LocallyLipschitzAt (h ∘ f) x :=
    composite_locallyLipschitzAt h f x h_contDiff h_convex
  have h_scalar_contDiff : ContDiff ℝ 1 (fun y : E ↦ ξ (f y)) := by
    -- The scalar evaluation route stays smooth because a continuous linear functional is `C¹`.
    change ContDiff ℝ 1 ((fun z : EuclideanSpace ℝ (Fin m) ↦ ξ z) ∘ f)
    exact ξ.contDiff.comp h_contDiff
  have h_scalar_local : LocallyLipschitzAt (fun y : E ↦ ξ (f y)) x :=
    h_scalar_contDiff.contDiffAt.locallyLipschitzAt
  have h_correction_local : LocallyLipschitzAt correction x := by
    -- Negating the scalar correction preserves the local Lipschitz control.
    simpa [correction] using h_scalar_local.neg
  have h_minorant_local : LocallyLipschitzAt minorant x := by
    -- The minorant `h ∘ f - ξ ∘ f` is the locally Lipschitz object used for stationarity.
    simpa [minorant, correction] using h_local_comp.add h_correction_local
  have h_minorant_min : IsMinOn minorant Set.univ x := by
    -- The subgradient inequality makes `x` a global minimizer of the minorant.
    rw [isMinOn_univ_iff]
    intro z
    have h_subgrad := (mem_subdifferentialAt_iff h (f x) ξ).mp hξ (f z)
    dsimp [minorant, correction]
    have h_map_sub : ξ (f z - f x) = ξ (f z) - ξ (f x) := by
      simp
    rw [h_map_sub] at h_subgrad
    linarith
  have h_zero_mem_minorant : (0 : StrongDual ℝ E) ∈ clarkeDifferential minorant x := by
    -- A local minimizer of the locally Lipschitz minorant is Clarke stationary.
    exact
      (isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential).mp <|
        (h_minorant_min.isLocalMin (by simp)).isClarkeStationaryPoint h_minorant_local
  have h_minorant_nonneg :
      0 ≤ clarkeDirectionalDerivReal minorant x d := by
    -- The zero generalized gradient forces every directional support value of the minorant
    -- to be nonnegative.
    simpa using
      (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
        minorant x h_minorant_local (0 : StrongDual ℝ E)).1 h_zero_mem_minorant d
  have h_minorant_le :
      clarkeDirectionalDerivReal minorant x d ≤
        clarkeDirectionalDerivReal (h ∘ f) x d +
          clarkeDirectionalDerivReal correction x d := by
    -- Compare the minorant support value with the sum of the composite term and its correction.
    simpa [minorant] using
      clarkeDirectionalDerivReal_add_le_of_locallyLipschitzAt
        (h ∘ f) correction x d h_local_comp h_correction_local
  have h_correction_eval :
      clarkeDirectionalDerivReal correction x d = -ξ ((fderiv ℝ f x) d) := by
    -- The smooth scalar correction differentiates to the pushed-forward linear form with a sign.
    simpa [correction] using
      clarkeDirectionalDerivReal_dual_comp_eq_eval_fderiv f x d (-ξ) h_contDiff
  have h_support_nonneg :
      0 ≤ clarkeDirectionalDerivReal (h ∘ f) x d +
        clarkeDirectionalDerivReal correction x d :=
    le_trans h_minorant_nonneg h_minorant_le
  rw [h_correction_eval] at h_support_nonneg
  linarith

/-- For a `C¹` map `f` and a globally convex scalar function `h`, each subgradient
of `h` at `f x` composed with `fderiv ℝ f x` belongs to the Clarke differential of `h ∘ f`
at `x`. -/
theorem pushforward_subgradient_mem_clarkeDifferential_comp
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)))
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h)
    (hξ : ξ ∈ subdifferentialAt h (f x)) :
    ξ.comp (fderiv ℝ f x) ∈ clarkeDifferential (h ∘ f) x := by
  have h_local_comp : LocallyLipschitzAt (h ∘ f) x :=
    composite_locallyLipschitzAt h f x h_contDiff h_convex
  -- Repackage the pointwise support inequality as Clarke-differential membership.
  refine (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
    (h ∘ f) x h_local_comp (ξ.comp (fderiv ℝ f x))).2 ?_
  intro d
  simpa using
    subdifferential_pushforward_value_le_clarkeDirectionalDerivReal_comp
      h f x d ξ h_contDiff h_convex hξ

/-- The derivative of the `i`-th component of a `C¹` map `f` along `d` is the
`i`-th coordinate of `fderiv ℝ f x d`. -/
private theorem fderiv_component_apply_eq
    (f : E → EuclideanSpace ℝ (Fin m)) (x d : E) (i : Fin m)
    (h_contDiff : ContDiff ℝ 1 f) :
    (fderiv ℝ (fun y : E ↦ f y i) x) d = (fderiv ℝ f x d) i := by
  let coord : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i (1 : ℝ))
  have h_coord_apply (v : EuclideanSpace ℝ (Fin m)) : coord v = v i := by
    simp [coord, EuclideanSpace.inner_single_left]
  have h_coord_fun : (fun y : E ↦ coord (f y)) = fun y : E ↦ f y i := by
    funext y
    exact h_coord_apply (f y)
  have h_coord_fderiv :
      fderiv ℝ (fun y : E ↦ coord (f y)) x = coord.comp (fderiv ℝ f x) := by
    -- Differentiate the `i`-th coordinate functional after the smooth inner map.
    simpa using (hasFDerivAt_dual_comp f x coord h_contDiff).fderiv
  -- Evaluate the differentiated coordinate functional at `d`.
  rw [← h_coord_fun, h_coord_fderiv]
  simpa using h_coord_apply ((fderiv ℝ f x) d)

/-- For a `C¹` inner map and a globally convex outer function, evaluating any Clarke
chain-rule generator on `d` gives a value bounded above by the first-order model. -/
private theorem chainRuleGenerator_eval_le_compositeNonsmoothDF
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n))
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h)
    {η : WeakDual ℝ (EuclideanSpace ℝ (Fin n))}
    (hη : η ∈ clarkeChainRuleGeneratorSet h f x) :
    η d ≤ compositeNonsmoothDF h f x d := by
  rcases hη with ⟨⟨ξ, ζ⟩, hpair, rfl⟩
  rcases hpair with ⟨hξ_clarke, hζ_mem⟩
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have hξ_sub : ξ ∈ subdifferentialAt h (f x) := by
    -- Under convexity, the outer Clarke differential is exactly the convex subdifferential.
    simpa [clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
      h (f x) h_convex h_outer_local] using hξ_clarke
  let S : Set ℝ :=
    ((fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ ξ ((fderiv ℝ f x) d)) '' subdifferentialAt h (f x))
  have hS_bdd : BddAbove S := by
    refine ⟨clarkeDirectionalDerivReal h (f x) ((fderiv ℝ f x) d), ?_⟩
    intro r hr
    rcases hr with ⟨ξ', hξ'_sub, rfl⟩
    have hξ'_clarke : ξ' ∈ clarkeDifferential h (f x) := by
      simpa [clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
        h (f x) h_convex h_outer_local] using hξ'_sub
    exact
      (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
        h (f x) h_outer_local ξ').1 hξ'_clarke ((fderiv ℝ f x) d)
  have hξ_mem_S : ξ ((fderiv ℝ f x) d) ∈ S := by
    exact ⟨ξ, hξ_sub, rfl⟩
  have h_generator_eval :
      (StrongDual.toWeakDual
          (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)) d =
        ξ ((fderiv ℝ f x) d) := by
    -- Normalize the chain-rule generator by replacing each component Clarke subgradient with the
    -- actual derivative of that smooth coordinate map.
    calc
      (StrongDual.toWeakDual
          (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)) d
        = (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i) d := by
            rfl
      _ = ∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) * ζ i d := by
            let ev : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ :=
              { toFun := fun θ ↦ θ d
                map_add' := by intro θ₁ θ₂; rfl
                map_smul' := by intro c θ; rfl }
            change ev (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i) =
              ∑ i : Fin m, ev ((ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)
            rw [map_sum]
      _ = ∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) * (fderiv ℝ f x d) i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have h_component_contDiff : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ f y i) := by
              exact ((contDiff_piLp (p := (2 : ENNReal))).1 h_contDiff) i
            have h_component_eq :
                ζ i = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ f y i) x := by
              exact (mem_clarkeDifferential_iff_eq_fderiv_of_contDiff
                (fun y : EuclideanSpace ℝ (Fin n) ↦ f y i) x (ζ i) h_component_contDiff).1 (hζ_mem i)
            rw [h_component_eq, fderiv_component_apply_eq f x d i h_contDiff]
      _ = ξ ((fderiv ℝ f x) d) := by
            symm
            simpa [mul_comm] using EuclideanSpace.dual_apply_eq_sum_mul_single ξ.toLinearMap ((fderiv ℝ f x) d)
  -- The normalized generator value belongs to the support image defining `DF(x, d)`.
  calc
    (StrongDual.toWeakDual (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)) d
      = ξ ((fderiv ℝ f x) d) := h_generator_eval
    _ ≤ sSup S := by
          exact le_csSup hS_bdd hξ_mem_S
    _ = compositeNonsmoothDF h f x d := by
          rw [show S =
            ((fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ ξ ((fderiv ℝ f x) d)) ''
              subdifferentialAt h (f x) : Set ℝ) by rfl]
          rw [← compositeNonsmoothDF_eq_sSup_image_subdifferentialEval_fderiv]

/-- For a `C¹` inner map and a globally convex outer function, the real Clarke
directional derivative of `h ∘ f` is the first-order model. -/
theorem clarkeDirectionalDerivReal_comp_eq_compositeNonsmoothDF
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n))
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    clarkeDirectionalDerivReal (h ∘ f) x d = compositeNonsmoothDF h f x d := by
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  let S : Set ℝ :=
    ((fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ ξ ((fderiv ℝ f x) d)) '' subdifferentialAt h (f x))
  have h_component_local : ∀ i : Fin m, LocallyLipschitzAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f y i) x := by
    -- Each scalar coordinate of the smooth inner map is locally Lipschitz.
    intro i
    exact (((contDiff_piLp (p := (2 : ENNReal))).1 h_contDiff) i).contDiffAt.locallyLipschitzAt
  have h_subdiff_nonempty : (subdifferentialAt h (f x)).Nonempty := by
    rcases clarkeDifferential_nonempty_of_locallyLipschitzAt h (f x) h_outer_local with ⟨ξ, hξ⟩
    refine ⟨ξ, ?_⟩
    simpa [clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
      h (f x) h_convex h_outer_local] using hξ
  have hS_nonempty : S.Nonempty := by
    rcases h_subdiff_nonempty with ⟨ξ, hξ⟩
    exact ⟨ξ ((fderiv ℝ f x) d), ⟨ξ, hξ, rfl⟩⟩
  have h_df_le_clarke :
      compositeNonsmoothDF h f x d ≤ clarkeDirectionalDerivReal (h ∘ f) x d := by
    -- Every pushed-forward outer subgradient contributes a support value below the Clarke
    -- directional derivative of the composite.
    rw [compositeNonsmoothDF_eq_sSup_image_subdifferentialEval_fderiv]
    change sSup S ≤ clarkeDirectionalDerivReal (h ∘ f) x d
    refine csSup_le hS_nonempty ?_
    rintro r ⟨ξ, hξ, rfl⟩
    exact
      subdifferential_pushforward_value_le_clarkeDirectionalDerivReal_comp
        h f x d ξ h_contDiff h_convex hξ
  have h_clarke_le_df :
      clarkeDirectionalDerivReal (h ∘ f) x d ≤ compositeNonsmoothDF h f x d := by
    have h_local_comp := locallyLipschitzAt_comp_of_components h f x
      h_component_local h_outer_local
    obtain ⟨ξ, hξ_mem, hξ_eval⟩ :=
      exists_mem_clarkeDifferential_eval_eq (h ∘ f) x d h_local_comp
    have hξ_hull := clarkeDifferential_comp_subset_weakClosedConvexHull
      h f x h_component_local h_outer_local ⟨ξ, hξ_mem, rfl⟩
    -- The evaluation bound on generators extends to the weak-* closed convex hull.
    let H : Set (WeakDual ℝ (EuclideanSpace ℝ (Fin n))) := {η | η d ≤ compositeNonsmoothDF h f x d}
    have hH_closed : IsClosed H :=
      isClosed_le (WeakDual.eval_continuous d) continuous_const
    have hH_convex : Convex ℝ H :=
      convex_halfSpace_le
        (show IsLinearMap ℝ (fun η : WeakDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ η d) from
          ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
        (compositeNonsmoothDF h f x d)
    have h_generator_subset : clarkeChainRuleGeneratorSet h f x ⊆ H :=
      fun _ hη ↦ chainRuleGenerator_eval_le_compositeNonsmoothDF h f x d h_contDiff h_convex hη
    have hξ_bound : StrongDual.toWeakDual ξ ∈ H :=
      closedConvexHull_min h_generator_subset hH_convex hH_closed hξ_hull
    change ξ d ≤ compositeNonsmoothDF h f x d at hξ_bound
    rwa [hξ_eval] at hξ_bound
  exact le_antisymm h_clarke_le_df h_df_le_clarke

/-- For a `C¹` inner map and a globally convex outer function, the extended-real
Clarke directional derivative of `h ∘ f` is the coercion of the real first-order model. -/
theorem clarkeDirectionalDeriv_comp_eq_compositeNonsmoothDF
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d : EuclideanSpace ℝ (Fin n))
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    clarkeDirectionalDeriv (h ∘ f) x d = compositeNonsmoothDF h f x d := by
  -- First reduce the `EReal` statement to the finite real-valued support identity.
  have h_local_comp : LocallyLipschitzAt (h ∘ f) x :=
    composite_locallyLipschitzAt h f x h_contDiff h_convex
  have h_real :
      clarkeDirectionalDerivReal (h ∘ f) x d = compositeNonsmoothDF h f x d :=
    clarkeDirectionalDerivReal_comp_eq_compositeNonsmoothDF h f x d h_contDiff h_convex
  calc
    clarkeDirectionalDeriv (h ∘ f) x d =
        ((clarkeDirectionalDerivReal (h ∘ f) x d : ℝ) : EReal) := by
          -- Local Lipschitz regularity lets us pass from the textbook real owner back to `EReal`.
          symm
          exact coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt (h ∘ f) x d h_local_comp
    _ = compositeNonsmoothDF h f x d := by
          -- Coerce the real-valued support identity obtained above.
          exact congrArg (fun r : ℝ ↦ (r : EReal)) h_real

/-- For a `C¹` inner map and a globally convex outer function, all Clarke directional
derivatives of `h ∘ f` at `x` are nonnegative exactly when the first-order model at `x` is
nonnegative in every direction. -/
theorem compositeNonsmoothStationaryCondition_iff_nonneg_compositeNonsmoothDF
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    (∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ clarkeDirectionalDeriv (h ∘ f) x d) ↔
      ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ compositeNonsmoothDF h f x d := by
  constructor
  · intro h_nonneg d
    -- Rewrite the Clarke derivative as the extended-real coercion of the model.
    have h_dir : (0 : EReal) ≤ compositeNonsmoothDF h f x d := by
      simpa [clarkeDirectionalDeriv_comp_eq_compositeNonsmoothDF h f x d h_contDiff h_convex]
        using h_nonneg d
    exact_mod_cast h_dir
  · intro h_nonneg d
    -- The converse is the same pointwise rewrite in the opposite direction.
    have h_dir : (0 : EReal) ≤ compositeNonsmoothDF h f x d := by
      exact_mod_cast h_nonneg d
    simpa [clarkeDirectionalDeriv_comp_eq_compositeNonsmoothDF h f x d h_contDiff h_convex]
      using h_dir

/-- For a `C¹` inner map and a globally convex outer function, zero belongs to the
Clarke differential of the locally Lipschitz composite at `x` exactly when the first-order model
at `x` is nonnegative in every direction. -/
theorem zero_mem_clarkeDifferential_comp_iff_nonneg_compositeNonsmoothDF
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    [LocallyLipschitzAt (h ∘ f) x]
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    0 ∈ clarkeDifferential (h ∘ f) x ↔
      ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ compositeNonsmoothDF h f x d := by
  -- Rewrite the Clarke-differential condition through the characterization of Clarke stationarity.
  rw [← isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential, isClarkeStationaryPoint_iff]
  exact compositeNonsmoothStationaryCondition_iff_nonneg_compositeNonsmoothDF
    h f x h_contDiff h_convex
