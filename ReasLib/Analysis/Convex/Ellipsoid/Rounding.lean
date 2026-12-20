/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import ReasLib.Analysis.Convex.Ellipsoid.Radius

public import ReasLib.Analysis.Convex.Ellipsoid.Support
public import ReasLib.Analysis.Matrix.RoundingUpdate
import ReasLib.Analysis.Convex.Compactness
import ReasLib.Analysis.Convex.SupportFunction.FiniteDomain
public import ReasLib.Analysis.Convex.OneSidedRounding
import ReasLib.Analysis.Seminorm.DualNorm
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real

/-!
# Ellipsoidal rounding

An ellipsoidal rounding sandwiches a set between a unit ellipsoid and a concentric dilation.
This module records rounding and initial approximation conditions and proves the inner
ellipsoid inclusions for two rank-one updates. The centrally symmetric update uses the
convex hull of the base ellipsoid and a pair of opposite points. The one-sided update uses
a single added point and allows the center to shift.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 7.
-/

public section

open scoped EllipsoidNotation

variable {n : ℕ}

/-- The unit ellipsoid with shape matrix `G` and center `v` is a `β`-rounding of `C`
when it lies inside `C` and `C` lies inside the ellipsoid of radius `β` with the same
shape matrix and center. -/
structure IsBetaRounding
    (C : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The affine unit ellipsoid `E(G, v) = W[1](v, G)` lies inside `C`. -/
  unit_ellipsoid_subset : E(G, v) ⊆ C
  /-- The set `C` lies inside the outer ellipsoid `W[β](v, G)`. -/
  subset_beta_ellipsoid : C ⊆ W[β](v, G)

namespace IsBetaRounding

/-- In a `β`-rounding of `C`, the radius-one matrix ellipsoid is contained in `C`
because it equals the affine unit ellipsoid. -/
theorem unit_matrixEllipsoid_subset
    {C : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsBetaRounding C β G v) :
    W[1](v, G) ⊆ C := by
  simpa [matrixEllipsoid_one_eq_affineEllipsoid] using h.unit_ellipsoid_subset

-- Keep the explicit Fact constructor transparent.
set_option linter.defProp false in
/-- A proof of a `β`-rounding of `C` gives a `Fact` pairing the inclusion of the radius-one
matrix ellipsoid in `C` with the inclusion of `C` in the radius-`β` matrix ellipsoid. -/
@[expose, implicit_reducible]
def toFact
    {C : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsBetaRounding C β G v) :
    Fact (W[1](v, G) ⊆ C ∧ C ⊆ W[β](v, G)) :=
  ⟨⟨h.unit_matrixEllipsoid_subset, h.subset_beta_ellipsoid⟩⟩

end IsBetaRounding

/-- An ellipsoidal rounding of `C` with parameter `gamma` is a positive-definite matrix `G`
whose centered unit ellipsoid lies in `C` and whose centered ellipsoid of radius
`gamma * Real.sqrt (n : ℝ)` contains `C`. -/
abbrev IsEllipsoidalRounding
    (C : Set (EuclideanSpace ℝ (Fin n))) (gamma : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.PosDef ∧ IsBetaRounding C (gamma * Real.sqrt (n : ℝ)) G (0 : EuclideanSpace ℝ (Fin n))

namespace IsEllipsoidalRounding

/-- The shape matrix of an ellipsoidal rounding is positive definite. -/
theorem posDef
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (h : IsEllipsoidalRounding C gamma G) : G.PosDef :=
  h.1

/-- An ellipsoidal rounding is a zero-centered `β`-rounding with outer radius
`β = gamma * Real.sqrt (n : ℝ)`. -/
theorem toIsBetaRounding
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (h : IsEllipsoidalRounding C gamma G) :
    IsBetaRounding C (gamma * Real.sqrt (n : ℝ)) G (0 : EuclideanSpace ℝ (Fin n)) :=
  h.2

/-- The centered unit ellipsoid of an ellipsoidal rounding lies inside `C`. -/
theorem unit_ellipsoid_subset
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (h : IsEllipsoidalRounding C gamma G) : W[1](G) ⊆ C := by
  simpa using h.toIsBetaRounding.unit_matrixEllipsoid_subset

/-- An ellipsoidal rounding contains `C` in the centered ellipsoid of radius
`gamma * Real.sqrt (n : ℝ)`. -/
theorem subset_outer_ellipsoid
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (h : IsEllipsoidalRounding C gamma G) : C ⊆ W[(gamma * Real.sqrt (n : ℝ))](G) := by
  simpa using h.toIsBetaRounding.subset_beta_ellipsoid

set_option linter.defProp false in
/-- An ellipsoidal rounding gives a `Fact` recording positive definiteness of `G`, containment
of its centered unit ellipsoid in `C`, and containment of `C` in its centered ellipsoid of
radius `gamma * Real.sqrt (n : ℝ)`. -/
@[expose, implicit_reducible]
def toFact
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (h : IsEllipsoidalRounding C gamma G) :
    Fact (G.PosDef ∧ W[1](G) ⊆ C ∧ C ⊆ W[(gamma * Real.sqrt (n : ℝ))](G)) where
  out := ⟨h.posDef, h.unit_ellipsoid_subset, h.subset_outer_ellipsoid⟩

end IsEllipsoidalRounding

/-- An initial approximation to `C` is a positive-definite matrix `G0` whose centered unit
ellipsoid lies in `C` and for which some centered ellipsoid of radius `R ≥ 1` contains `C`. -/
abbrev IsInitialApproximation
    (C : Set (EuclideanSpace ℝ (Fin n))) (G0 : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G0.PosDef ∧ ∃ R : ℝ, 1 ≤ R ∧ IsBetaRounding C R G0 (0 : EuclideanSpace ℝ (Fin n))

namespace IsInitialApproximation

/-- The matrix of an initial approximation is positive definite. -/
theorem posDef
    {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ}
    (h : IsInitialApproximation C G0) : G0.PosDef :=
  h.1

/-- An initial approximation gives a zero-centered rounding at some outer radius `R ≥ 1`. -/
theorem exists_betaRounding
    {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ}
    (h : IsInitialApproximation C G0) :
    ∃ R : ℝ, 1 ≤ R ∧ IsBetaRounding C R G0 (0 : EuclideanSpace ℝ (Fin n)) :=
  h.2

/-- The centered unit ellipsoid of an initial approximation lies inside `C`. -/
theorem unit_ellipsoid_subset
    {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ}
    (h : IsInitialApproximation C G0) : W[1](G0) ⊆ C := by
  rcases h.exists_betaRounding with ⟨R, hR, hrounding⟩
  simpa using hrounding.unit_matrixEllipsoid_subset

/-- For an initial approximation, a centered ellipsoid of some radius `R ≥ 1` contains `C`. -/
theorem exists_outer_radius
    {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ}
    (h : IsInitialApproximation C G0) : ∃ R : ℝ, 1 ≤ R ∧ C ⊆ W[R](G0) := by
  rcases h.exists_betaRounding with ⟨R, hR, hrounding⟩
  exact ⟨R, hR, by simpa using hrounding.subset_beta_ellipsoid⟩

end IsInitialApproximation

/-- A translated `γ n`-rounding of a convex set `C` has center `v` and positive-definite
shape matrix `G`, with `γ > 1`. Its unit ellipsoid lies in `C`, and the ellipsoid with
the same center and shape matrix at radius `γ * (n : ℝ)` contains `C`. -/
structure IsGammaNRounding
    (C : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop extends IsBetaRounding C (γ * (n : ℝ)) G v where
  /-- The ambient set `C` is convex. -/
  convex : Convex ℝ C
  /-- The rounding parameter satisfies `γ > 1`. -/
  one_lt_gamma : 1 < γ
  /-- The rounding matrix is positive definite. -/
  posDef : G.PosDef

namespace IsGammaNRounding

/-- The center of a translated `γ n`-rounding lies in the interior of `C`, since the
positive-definite unit ellipsoid lies in `C`. -/
theorem center_mem_interior
    {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsGammaNRounding C γ G v) :
    v ∈ interior C := by
  have hsubset : E(G, v) ⊆ C := h.toIsBetaRounding.unit_ellipsoid_subset
  exact interior_mono hsubset (center_mem_interior_affineEllipsoid G v h.posDef)

/-- A set with a translated `γ n`-rounding has nonempty interior, witnessed by the center. -/
theorem interior_nonempty
    {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsGammaNRounding C γ G v) :
    (interior C).Nonempty :=
  ⟨v, h.center_mem_interior⟩

/-- The radius-one matrix ellipsoid of a translated `γ n`-rounding lies inside `C`. -/
theorem unit_matrixEllipsoid_subset
    {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsGammaNRounding C γ G v) :
    W[1](v, G) ⊆ C := by
  exact h.toIsBetaRounding.unit_matrixEllipsoid_subset

/-- In a translated `γ n`-rounding, `C` lies in the ellipsoid with center `v`,
shape matrix `G`, and radius `γ * (n : ℝ)`. -/
theorem subset_outer_ellipsoid
    {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsGammaNRounding C γ G v) :
    C ⊆ W[(γ * (n : ℝ))](v, G) := by
  exact h.toIsBetaRounding.subset_beta_ellipsoid

set_option linter.defProp false in
/-- A translated `γ n`-rounding gives a `Fact` whose proof is the inherited `β`-rounding
at outer radius `β = γ * (n : ℝ)`. -/
@[expose, implicit_reducible]
def toBetaRoundingFact
    {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsGammaNRounding C γ G v) :
    Fact (IsBetaRounding C (γ * (n : ℝ)) G v) :=
  ⟨h.toIsBetaRounding⟩

end IsGammaNRounding

noncomputable section

open scoped PositiveDefMatrixNorm

/-- The signed augmented hull `C_{± g}(G)` is the convex hull of the centered unit ellipsoid
`E(G, 0)` and the two points `g` and `-g`. -/
@[expose] def rankOneUpdateAugmentedHull
    (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (E(G, (0 : EuclideanSpace ℝ (Fin n))) ∪ ({g, -g} : Set (EuclideanSpace ℝ (Fin n))))

/-- Expanding `rankOneUpdateAugmentedHull G g` gives the convex hull of `E(G, 0) ∪ {g, -g}`. -/
theorem rankOneUpdateAugmentedHull_def
    (G : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    rankOneUpdateAugmentedHull G g =
      convexHull ℝ (E(G, (0 : EuclideanSpace ℝ (Fin n))) ∪ ({g, -g} : Set (EuclideanSpace ℝ (Fin n)))) :=
  rfl

/-- For a positive-definite matrix `G`, the signed augmented hull of shape `G⁻¹` is
the convex hull of the primal `G`-unit ball and the points `g` and `-g`. -/
theorem rankOneUpdateAugmentedHull_inv_eq_convexHull_primalUnitBall
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    rankOneUpdateAugmentedHull G.1⁻¹ g =
      convexHull ℝ ({x : EuclideanSpace ℝ (Fin n) | ‖x‖[G] ≤ 1} ∪
        ({g, -g} : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [rankOneUpdateAugmentedHull_def]
  refine congrArg (convexHull ℝ) ?_
  ext x
  simp [mem_affineEllipsoid_inv_iff_norm_le_one]

/-- For positive-definite `G`, the convex hull of `E(G, 0)` and the points `±g` is compact. -/
lemma rankOneUpdateAugmentedHull_isCompact
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    IsCompact (rankOneUpdateAugmentedHull G g) := by
  have hEllipsoidCompact : IsCompact (E(G, (0 : EuclideanSpace ℝ (Fin n)))) :=
    affineEllipsoid_isCompact_of_posDef G hG (0 : EuclideanSpace ℝ (Fin n))
  have hEllipsoidConvex : Convex ℝ (E(G, (0 : EuclideanSpace ℝ (Fin n)))) :=
    affineEllipsoid_convex_of_posDef G hG
  have hEllipsoidNonempty : (E(G, (0 : EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    exact ⟨0, center_mem_affineEllipsoid G (0 : EuclideanSpace ℝ (Fin n))⟩
  have hPairNonempty : ({g, -g} : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    simp
  have hPairFinite : ({g, -g} : Set (EuclideanSpace ℝ (Fin n))).Finite := by
    simp
  have hPairCompact : IsCompact (convexHull ℝ ({g, -g} : Set (EuclideanSpace ℝ (Fin n)))) :=
    hPairFinite.isCompact_convexHull ℝ
  -- Express the signed hull as a convex join of two compact convex pieces.
  rw [rankOneUpdateAugmentedHull_def, convexHull_union hEllipsoidNonempty hPairNonempty,
    hEllipsoidConvex.convexHull_eq]
  exact hEllipsoidCompact.convexJoin hPairCompact

/-- For positive-definite `G`, the support of the signed augmented hull in direction `x`
is the maximum of the primal `G`-norm of `x` and `|⟪g, x⟫|`. -/
lemma SupportFunction.primal_rankOneUpdateAugmentedHull_eq_max
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g x : EuclideanSpace ℝ (Fin n)) :
    SupportFunction.support_function_primal (rankOneUpdateAugmentedHull G g) x =
      max ((((‖x‖[⟨G, hG⟩] : ℝ)) : EReal))
        ((((|inner ℝ g x| : ℝ)) : EReal)) := by
  -- Normalize the convex hull support once, then compute the symmetric-pair support explicitly.
  rw [rankOneUpdateAugmentedHull_def, SupportFunction.support_function_primal_convexHull_union_apply]
  rw [SupportFunction.primal_affineEllipsoid_zero_eq_norm,
    SupportFunction.primal_pair_neg_eq_abs_inner]

/-- For positive-definite `G` and `α ∈ [0, 1)`, the centered unit ellipsoid of the interpolated
shape matrix `G(α)` is contained in the convex hull of `E(G, 0)` and `±g`. -/
theorem rankOneUpdatedMatrix_affineEllipsoid_subset_augmentedHull
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    E(centralSymmetricRoundingUpdatedMatrix G g α, (0 : EuclideanSpace ℝ (Fin n))) ⊆
      rankOneUpdateAugmentedHull G g := by
  have hUpdatedPos :
      (centralSymmetricRoundingUpdatedMatrix G g α).PosDef :=
    centralSymmetricRoundingUpdatedMatrix_posDef G hG g hα
  have hHullNonempty : (rankOneUpdateAugmentedHull G g).Nonempty := by
    -- The center `0` of the base ellipsoid already lies in the augmented hull.
    refine ⟨0, ?_⟩
    rw [rankOneUpdateAugmentedHull_def]
    exact subset_convexHull ℝ _ (Or.inl (center_mem_affineEllipsoid G (0 : EuclideanSpace ℝ (Fin n))))
  have hHullClosed : IsClosed (rankOneUpdateAugmentedHull G g) :=
    (rankOneUpdateAugmentedHull_isCompact G hG g).isClosed
  have hHullConvex : Convex ℝ (rankOneUpdateAugmentedHull G g) := by
    simpa [rankOneUpdateAugmentedHull_def] using
      (convex_convexHull ℝ (E(G, (0 : EuclideanSpace ℝ (Fin n))) ∪ ({g, -g} : Set (EuclideanSpace ℝ (Fin n)))))
  -- Compare the two support functions after rewriting them to their explicit normal forms.
  refine SupportFunction.subset_of_support_function_le_on_finite_domain
    (E(centralSymmetricRoundingUpdatedMatrix G g α, (0 : EuclideanSpace ℝ (Fin n)))) (rankOneUpdateAugmentedHull G g)
    hHullNonempty hHullClosed hHullConvex ?_
  intro x _
  rw [SupportFunction.primal_affineEllipsoid_zero_eq_norm
      (centralSymmetricRoundingUpdatedMatrix G g α) hUpdatedPos,
    SupportFunction.primal_rankOneUpdateAugmentedHull_eq_max G hG g x]
  have hmax_coe :
      (((max ‖x‖[⟨G, hG⟩] |inner ℝ g x| : ℝ)) : EReal) =
        max ((((‖x‖[⟨G, hG⟩] : ℝ)) : EReal)) ((((|inner ℝ g x| : ℝ)) : EReal)) := by
    by_cases hcompare : ‖x‖[⟨G, hG⟩] ≤ |inner ℝ g x|
    · rw [max_eq_right hcompare, max_eq_right]
      exact_mod_cast hcompare
    · have hcompare' : |inner ℝ g x| ≤ ‖x‖[⟨G, hG⟩] := le_of_not_ge hcompare
      rw [max_eq_left hcompare', max_eq_left]
      exact_mod_cast hcompare'
  change
    ((((‖x‖[⟨centralSymmetricRoundingUpdatedMatrix G g α, hUpdatedPos⟩] : ℝ)) : EReal) ≤
      max ((((‖x‖[⟨G, hG⟩] : ℝ)) : EReal)) ((((|inner ℝ g x| : ℝ)) : EReal)))
  have hreal :
      ‖x‖[⟨centralSymmetricRoundingUpdatedMatrix G g α, hUpdatedPos⟩] ≤
        max ‖x‖[⟨G, hG⟩] |inner ℝ g x| :=
    centralSymmetricRoundingUpdatedMatrix_primalNorm_le_max G hG g x hα
  have hrealE :
      ((((‖x‖[⟨centralSymmetricRoundingUpdatedMatrix G g α, hUpdatedPos⟩] : ℝ)) : EReal) ≤
        (((max ‖x‖[⟨G, hG⟩] |inner ℝ g x| : ℝ)) : EReal)) := by
    exact_mod_cast hreal
  simpa [hmax_coe] using hrealE

open scoped Matrix

/-- The squared primal norm for the updated shape is the scaled base norm squared plus the rank-one
correction along `g`. -/
private lemma oneSidedRoundingUpdatedMatrix_primalNorm_sq
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α,
      oneSidedRoundingUpdatedMatrix_posDef_of_mem_Ico G g hα⟩] ^ (2 : ℕ) =
      (1 - α) * ‖x‖[G] ^ (2 : ℕ) +
        ((α / ‖g‖[G,*]) +
            (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) *
          (inner ℝ g x) ^ (2 : ℕ) :=
  by
  let updated : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} :=
    ⟨oneSidedRoundingUpdatedMatrix G g α, oneSidedRoundingUpdatedMatrix_posDef_of_mem_Ico G g hα⟩
  -- Rewrite the squared norm through the updated quadratic form and then use the bridge lemma.
  calc
    ‖x‖[updated] ^ (2 : ℕ) =
        inner ℝ ((Matrix.toEuclideanLin updated.1) x) x := by
          simpa [updated] using positiveDefMatrixNorm_sq_eq_inner updated x
    _ = (1 - α) * ‖x‖[G] ^ (2 : ℕ) +
          ((α / ‖g‖[G,*]) +
              (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) *
            (inner ℝ g x) ^ (2 : ℕ) := by
          simpa [updated] using oneSidedRoundingUpdatedMatrix_quadratic G g x α

/-- The support of an affine ellipsoid is bounded above by the center pairing plus the centered
support. -/
private lemma primal_affineEllipsoid_translate_le
    (H : Matrix (Fin n) (Fin n) ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    SupportFunction.support_function_primal (E(H, v)) x ≤
      (inner ℝ v x : EReal) +
        SupportFunction.support_function_primal (E(H, (0 : EuclideanSpace ℝ (Fin n)))) x := by
  refine SupportFunction.support_function_primal_le_iff.mpr ?_
  intro y hy
  have hy0 : y - v ∈ E(H, (0 : EuclideanSpace ℝ (Fin n))) := by
    -- Recenter the membership witness so the remaining support term is centered at the origin.
    rw [mem_affineEllipsoid_iff] at hy ⊢
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy
  have hsupport :
      ((inner ℝ (y - v) x : ℝ) : EReal) ≤
        SupportFunction.support_function_primal (E(H, (0 : EuclideanSpace ℝ (Fin n)))) x := by
    -- The translated residual is one admissible centered support witness.
    rw [SupportFunction.support_function_primal_apply_eq_sSup]
    exact le_sSup ⟨y - v, hy0, rfl⟩
  have hdecomp : v + (y - v) = y := by
    abel
  -- Split the translated pairing into the center term and the centered residual term.
  calc
    ((inner ℝ y x : ℝ) : EReal)
        = ((inner ℝ (v + (y - v)) x : ℝ) : EReal) := by
            exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ((inner ℝ z x : ℝ) : EReal)) hdecomp.symm
    _ = ((inner ℝ v x + inner ℝ (y - v) x : ℝ) : EReal) := by
          rw [inner_add_left]
    _ = (inner ℝ v x : EReal) + ((inner ℝ (y - v) x : ℝ) : EReal) := by
          rw [EReal.coe_add]
    _ ≤ (inner ℝ v x : EReal) +
          SupportFunction.support_function_primal (E(H, (0 : EuclideanSpace ℝ (Fin n)))) x := by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hsupport (inner ℝ v x : EReal)

/-- A vector of zero dual norm for a positive-definite shape is zero. -/
private lemma eq_zero_of_dualNorm_eq_zero
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) {g : EuclideanSpace ℝ (Fin n)}
    (hzero : ‖g‖[G,*] = 0) :
    g = 0 := by
  by_contra hg0
  have hquad_eq_zero :
      inner ℝ g ((Matrix.toEuclideanLin G.1⁻¹) g) = 0 := by
    simpa only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (positiveDefMatrixNorm_dualNorm_sq_eq_inner_inv G g).symm
  have hg_coord : g.ofLp ≠ 0 := by
    intro hg_coord
    apply hg0
    ext i
    exact congrArg (fun y : Fin n → ℝ ↦ y i) hg_coord
  have hdot_pos : 0 < dotProduct g.ofLp (G.1⁻¹ *ᵥ g.ofLp) :=
    G.2.inv.dotProduct_mulVec_pos hg_coord
  have hinner_eq :
      inner ℝ g ((Matrix.toEuclideanLin G.1⁻¹) g) =
        dotProduct g.ofLp (G.1⁻¹ *ᵥ g.ofLp) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      EuclideanSpace.inner_eq_star_dotProduct g ((Matrix.toEuclideanLin G.1⁻¹) g)
  rw [hinner_eq] at hquad_eq_zero
  exact hdot_pos.ne' hquad_eq_zero

/-- If the pairing with `g` is at most the base primal norm, then that norm bounds the shifted
support for a feasible step at nonzero dual radius. -/
private lemma oneSidedShiftedSupport_le_baseNorm_of_inner_le
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hr0 : ‖g‖[G,*] ≠ 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcmp : inner ℝ g x ≤ ‖x‖[G]) :
    ((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
        ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α,
          oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα⟩] ≤
      ‖x‖[G] := by
  let r : ℝ := ‖g‖[G,*]
  let a : ℝ := ‖x‖[G]
  let b : ℝ := inner ℝ g x
  let s : ℝ := ((r - 1) / (2 * r)) * α
  let updated : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} :=
    ⟨oneSidedRoundingUpdatedMatrix G g α, oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα⟩
  let updatedIco : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} :=
    ⟨oneSidedRoundingUpdatedMatrix G g α, oneSidedRoundingUpdatedMatrix_posDef_of_mem_Ico G g hα⟩
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α < 1 := hα.2
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
    exact Real.sqrt_nonneg _
  have hr_pos : 0 < r := by
    exact lt_of_le_of_ne hr_nonneg (by simpa [r] using hr0.symm)
  have ha_nonneg : 0 ≤ a := apply_nonneg (positiveDefMatrixNorm G.1 G.2) x
  have hupdated_nonneg : 0 ≤ ‖x‖[updated] :=
    apply_nonneg (positiveDefMatrixNorm updated.1 updated.2) x
  have hupdated_eq : updated = updatedIco := by
    apply Subtype.ext
    simp [updated, updatedIco]
  -- The lower duality estimate comes from applying the dual pairing bound to `-x`.
  have hdual_lower : -b ≤ r * a := by
    have hinner :
        inner ℝ g (-x) ≤ ‖g‖[G,*] * ‖-x‖[G] := by
      simpa [mul_comm] using
        Seminorm.inner_le_dualNorm_mul (positiveDefMatrixNorm G.1 G.2) (-x) g
    simpa [a, b, r] using hinner
  have hgap :
      (a - s * b) ^ (2 : ℕ) - ‖x‖[updated] ^ (2 : ℕ) =
        (α / r) * (a - b) * (r * a + b) := by
    -- Rewrite the updated norm square to isolate the scalar branch identity.
    rw [hupdated_eq]
    dsimp [a, b, r, s, updatedIco]
    rw [oneSidedRoundingUpdatedMatrix_primalNorm_sq G g x hα]
    field_simp [hr0]
    ring
  have hgap_nonneg : 0 ≤ (α / r) * (a - b) * (r * a + b) := by
    have hdiv_nonneg : 0 ≤ α / r := div_nonneg hα0 hr_pos.le
    have hab_nonneg : 0 ≤ a - b := sub_nonneg.mpr hcmp
    have hsum_nonneg : 0 ≤ r * a + b := by
      nlinarith
    exact mul_nonneg (mul_nonneg hdiv_nonneg hab_nonneg) hsum_nonneg
  have hsq :
      ‖x‖[updated] ^ (2 : ℕ) ≤ (a - s * b) ^ (2 : ℕ) := by
    nlinarith [hgap, hgap_nonneg]
  have hright_nonneg : 0 ≤ a - s * b := by
    by_cases hs_nonneg : 0 ≤ s
    · have hs_le_half : s ≤ (1 : ℝ) / 2 := by
        have hcoeff_le :
            (r - 1) / (2 * r) ≤ (1 : ℝ) / 2 := by
          field_simp [hr_pos.ne']
          nlinarith
        have hs_le_alpha :
            s ≤ ((1 : ℝ) / 2) * α := by
          dsimp [s]
          exact mul_le_mul_of_nonneg_right hcoeff_le hα0
        nlinarith
      have hmul : s * b ≤ s * a := mul_le_mul_of_nonneg_left hcmp hs_nonneg
      nlinarith
    · have hs_neg : s < 0 := lt_of_not_ge hs_nonneg
      have hb_lower : -(r * a) ≤ b := by
        nlinarith
      have hmul : s * b ≤ s * (-(r * a)) := by
        exact mul_le_mul_of_nonpos_left hb_lower hs_neg.le
      have hfac_pos : 0 < 1 + s * r := by
        dsimp [s]
        field_simp [hr_pos.ne']
        nlinarith
      have hbase_nonneg : 0 ≤ a - s * (-(r * a)) := by
        calc
          0 ≤ a * (1 + s * r) := mul_nonneg ha_nonneg hfac_pos.le
          _ = a - s * (-(r * a)) := by ring
      nlinarith
  -- Compare squares in the nonnegative regime and then rearrange.
  have hle : ‖x‖[updated] ≤ a - s * b := le_of_sq_le_sq hsq hright_nonneg
  nlinarith

/-- If the pairing with `g` is at least the base primal norm, then that pairing bounds the shifted
support for a feasible step at nonzero dual radius. -/
private lemma oneSidedShiftedSupport_le_inner_of_norm_le_inner
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hr0 : ‖g‖[G,*] ≠ 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcmp : ‖x‖[G] ≤ inner ℝ g x) :
    ((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
        ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α,
          oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα⟩] ≤
      inner ℝ g x := by
  let r : ℝ := ‖g‖[G,*]
  let a : ℝ := ‖x‖[G]
  let b : ℝ := inner ℝ g x
  let s : ℝ := ((r - 1) / (2 * r)) * α
  let updated : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} :=
    ⟨oneSidedRoundingUpdatedMatrix G g α, oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα⟩
  let updatedIco : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} :=
    ⟨oneSidedRoundingUpdatedMatrix G g α, oneSidedRoundingUpdatedMatrix_posDef_of_mem_Ico G g hα⟩
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α < 1 := hα.2
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
    exact Real.sqrt_nonneg _
  have hr_pos : 0 < r := by
    exact lt_of_le_of_ne hr_nonneg (by simpa [r] using hr0.symm)
  have ha_nonneg : 0 ≤ a := apply_nonneg (positiveDefMatrixNorm G.1 G.2) x
  have hb_nonneg : 0 ≤ b := le_trans ha_nonneg hcmp
  have hupdated_eq : updated = updatedIco := by
    apply Subtype.ext
    simp [updated, updatedIco]
  have hgap :
      ((1 - s) * b) ^ (2 : ℕ) - ‖x‖[updated] ^ (2 : ℕ) =
        (1 - α) * (b ^ (2 : ℕ) - a ^ (2 : ℕ)) := by
    -- Rewrite the updated norm square and normalize the right-branch square identity.
    rw [hupdated_eq]
    dsimp [a, b, r, s, updatedIco]
    rw [oneSidedRoundingUpdatedMatrix_primalNorm_sq G g x hα]
    field_simp [hr0]
    ring
  have hgap_nonneg : 0 ≤ (1 - α) * (b ^ (2 : ℕ) - a ^ (2 : ℕ)) := by
    have hone_sub_nonneg : 0 ≤ 1 - α := by
      linarith
    have hsq_nonneg : 0 ≤ b ^ (2 : ℕ) - a ^ (2 : ℕ) := by
      nlinarith
    exact mul_nonneg hone_sub_nonneg hsq_nonneg
  have hsq :
      ‖x‖[updated] ^ (2 : ℕ) ≤ ((1 - s) * b) ^ (2 : ℕ) := by
    nlinarith [hgap, hgap_nonneg]
  have hs_lt_one : s < 1 := by
    by_cases hcoeff_nonneg : 0 ≤ (r - 1) / (2 * r)
    · have hcoeff_lt :
          (r - 1) / (2 * r) < (1 : ℝ) / 2 := by
        field_simp [hr_pos.ne']
        nlinarith
      have hs_le :
          s ≤ ((1 : ℝ) / 2) * α := by
        dsimp [s]
        exact mul_le_mul_of_nonneg_right hcoeff_lt.le hα0
      nlinarith
    · have hs_nonpos : s ≤ 0 := by
        dsimp [s]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hcoeff_nonneg) hα0
      linarith
  have hright_nonneg : 0 ≤ (1 - s) * b := by
    nlinarith
  -- Compare squares and then recover the desired linear inequality.
  have hle : ‖x‖[updated] ≤ (1 - s) * b := le_of_sq_le_sq hsq hright_nonneg
  nlinarith

/-- For a feasible step at nonzero dual radius, the shifted support is bounded by the maximum of the
base primal norm and the pairing with `g`. -/
private lemma oneSidedRoundingShiftedSupport_le_max
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hr0 : ‖g‖[G,*] ≠ 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
        ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α,
          oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα⟩] ≤
      max ‖x‖[G] (inner ℝ g x) :=
  by
  by_cases hcmp : inner ℝ g x ≤ ‖x‖[G]
  · calc
      ((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
          ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α,
            oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα⟩]
        ≤ ‖x‖[G] :=
          oneSidedShiftedSupport_le_baseNorm_of_inner_le G g x hr0 hα hcmp
      _ ≤ max ‖x‖[G] (inner ℝ g x) := le_max_left _ _
  · have hcmp' : ‖x‖[G] ≤ inner ℝ g x := le_of_not_ge hcmp
    calc
      ((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
          ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α,
            oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα⟩]
        ≤ inner ℝ g x :=
          oneSidedShiftedSupport_le_inner_of_norm_le_inner G g x hr0 hα hcmp'
      _ ≤ max ‖x‖[G] (inner ℝ g x) := le_max_right _ _

/-- At zero dual radius, the centered unit ellipsoid with shape `(1 - α) • G.1` lies in the convex
hull of the base unit ellipsoid and `{g}` for `α ∈ [0, 1)`. -/
theorem centeredOneSidedRoundingEllipsoid_subset_hull_of_dualNorm_eq_zero
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hzero : ‖g‖[G,*] = 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    W[1]((0 : EuclideanSpace ℝ (Fin n)), ((1 - α) • G.1)) ⊆
      convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hg_zero : g = 0 := eq_zero_of_dualNorm_eq_zero G hzero
  subst hg_zero
  have hone_sub_pos : 0 < 1 - α := by
    linarith [hα.2]
  have hscaledPos : ((1 - α) • G.1).PosDef := G.2.smul hone_sub_pos
  have hBaseCompact : IsCompact (W[1](G.1) : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [centeredMatrixEllipsoid_one_eq_affineEllipsoid] using
      affineEllipsoid_isCompact_of_posDef G.1 G.2 (0 : EuclideanSpace ℝ (Fin n))
  have hBaseNonempty : (W[1](G.1) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    refine ⟨0, ?_⟩
    simpa [centeredMatrixEllipsoid_one_eq_affineEllipsoid] using
      center_mem_affineEllipsoid G.1 (0 : EuclideanSpace ℝ (Fin n))
  have hBaseConvex : Convex ℝ (W[1](G.1) : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [centeredMatrixEllipsoid_one_eq_affineEllipsoid] using
      affineEllipsoid_convex_of_posDef G.1 G.2
  have hscaled_subset_base : W[1]((0 : EuclideanSpace ℝ (Fin n)), ((1 - α) • G.1)) ⊆ W[1](G.1) := by
    refine SupportFunction.subset_of_support_function_le_on_finite_domain
      (W[1]((0 : EuclideanSpace ℝ (Fin n)), ((1 - α) • G.1))) (W[1](G.1))
      hBaseNonempty hBaseCompact.isClosed hBaseConvex ?_
    intro x hxdom
    rw [matrixEllipsoid_one_eq_affineEllipsoid,
      centeredMatrixEllipsoid_one_eq_affineEllipsoid]
    simp only [
      SupportFunction.primal_affineEllipsoid_zero_eq_norm ((1 - α) • G.1) hscaledPos,
      SupportFunction.primal_affineEllipsoid_zero_eq_norm G.1 G.2]
    change
      ((((‖x‖[⟨(1 - α) • G.1, hscaledPos⟩] : ℝ)) : EReal) ≤
        (((‖x‖[G] : ℝ)) : EReal))
    have hscaled_sq :
        ‖x‖[⟨(1 - α) • G.1, hscaledPos⟩] ^ (2 : ℕ) =
          (1 - α) * ‖x‖[G] ^ (2 : ℕ) := by
      calc
        ‖x‖[⟨(1 - α) • G.1, hscaledPos⟩] ^ (2 : ℕ) =
            inner ℝ ((Matrix.toEuclideanLin ((1 - α) • G.1)) x) x := by
              simpa using
                positiveDefMatrixNorm_sq_eq_inner
                  (⟨(1 - α) • G.1, hscaledPos⟩ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) x
        _ = (1 - α) * inner ℝ ((Matrix.toEuclideanLin G.1) x) x := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, real_inner_smul_left]
        _ = (1 - α) * ‖x‖[G] ^ (2 : ℕ) := by
              rw [← positiveDefMatrixNorm_sq_eq_inner G x]
    have hscaled_le :
        ‖x‖[⟨(1 - α) • G.1, hscaledPos⟩] ≤ ‖x‖[G] := by
      have hone_sub_le_one : 1 - α ≤ 1 := by
        linarith [hα.1]
      have hnorm_nonneg : 0 ≤ ‖x‖[G] := apply_nonneg (positiveDefMatrixNorm G.1 G.2) x
      have hsq :
          ‖x‖[⟨(1 - α) • G.1, hscaledPos⟩] ^ (2 : ℕ) ≤ ‖x‖[G] ^ (2 : ℕ) := by
        rw [hscaled_sq]
        nlinarith
      exact le_of_sq_le_sq hsq hnorm_nonneg
    exact_mod_cast hscaled_le
  refine hscaled_subset_base.trans ?_
  intro x hx
  exact subset_convexHull ℝ (W[1](G.1) ∪ ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n)))) (Or.inl hx)

/-- For a step in `[0, 1)` at nonzero dual radius `r`, the updated unit ellipsoid centered at `((r -
1) / (2r)) α • g` lies in the convex hull of the base unit ellipsoid of shape `G.1` and `{g}`. -/
theorem oneSidedRoundingEllipsoid_subset_convexHullOfWeightedUnitBallAndPoint
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hr0 : ‖g‖[G,*] ≠ 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    W[1](((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) • g),
      (oneSidedRoundingUpdatedMatrix G g α)) ⊆
        convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n)))) := by
  let shift : EuclideanSpace ℝ (Fin n) := ((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) • g)
  let source : Set (EuclideanSpace ℝ (Fin n)) := matrixEllipsoid (oneSidedRoundingUpdatedMatrix G g α) shift 1
  let hull : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n))))
  have hUpdatedPos :
      (oneSidedRoundingUpdatedMatrix G g α).PosDef :=
    oneSidedRoundingUpdatedMatrix_posDef G g hr0 hα
  have hBaseCompact : IsCompact (W[1](G.1) : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [centeredMatrixEllipsoid_one_eq_affineEllipsoid] using
      affineEllipsoid_isCompact_of_posDef G.1 G.2 (0 : EuclideanSpace ℝ (Fin n))
  have hBaseConvex : Convex ℝ (W[1](G.1) : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [centeredMatrixEllipsoid_one_eq_affineEllipsoid] using
      affineEllipsoid_convex_of_posDef G.1 G.2
  have hBaseNonempty : (W[1](G.1) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    refine ⟨0, ?_⟩
    simpa [centeredMatrixEllipsoid_one_eq_affineEllipsoid] using
      center_mem_affineEllipsoid G.1 (0 : EuclideanSpace ℝ (Fin n))
  have hPointNonempty : ({g} : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    simp
  have hPointFinite : ({g} : Set (EuclideanSpace ℝ (Fin n))).Finite := by
    simp
  have hPointCompact : IsCompact (convexHull ℝ ({g} : Set (EuclideanSpace ℝ (Fin n)))) :=
    hPointFinite.isCompact_convexHull ℝ
  have hHullCompact :
      IsCompact hull := by
    dsimp [hull]
    rw [convexHull_union hBaseNonempty hPointNonempty, hBaseConvex.convexHull_eq]
    exact hBaseCompact.convexJoin hPointCompact
  have hHullNonempty :
      hull.Nonempty := by
    rcases hBaseNonempty with ⟨y, hy⟩
    exact ⟨y, by
      dsimp [hull]
      exact subset_convexHull ℝ _ (Or.inl hy)⟩
  have hHullConvex : Convex ℝ hull := by
    dsimp [hull]
    simpa using convex_convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n))))
  -- Compare the source ellipsoid and the target hull through their support functions.
  refine SupportFunction.subset_of_support_function_le_on_finite_domain source hull
    hHullNonempty hHullCompact.isClosed hHullConvex ?_
  intro x hxdom
  have hsource :
      SupportFunction.support_function_primal source x ≤
        (((((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
          ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α, hUpdatedPos⟩]) : ℝ) : EReal) := by
    calc
      SupportFunction.support_function_primal source x
          = SupportFunction.support_function_primal (E(oneSidedRoundingUpdatedMatrix G g α, shift)) x := by
              simp [source, matrixEllipsoid_one_eq_affineEllipsoid]
      _ ≤ (inner ℝ shift x : EReal) +
            SupportFunction.support_function_primal (E(oneSidedRoundingUpdatedMatrix G g α, (0 : EuclideanSpace ℝ (Fin n)))) x :=
              primal_affineEllipsoid_translate_le
                (oneSidedRoundingUpdatedMatrix G g α) shift x
      _ = (inner ℝ shift x : EReal) +
            (((‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α, hUpdatedPos⟩] : ℝ)) : EReal) := by
              rw [SupportFunction.primal_affineEllipsoid_zero_eq_norm
                (oneSidedRoundingUpdatedMatrix G g α) hUpdatedPos]
      _ =
          (((((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
            ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α, hUpdatedPos⟩]) : ℝ) : EReal) := by
              rw [show (inner ℝ shift x : EReal) =
                  ((((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x : ℝ)) : EReal) by
                    simp [shift, real_inner_smul_left, mul_comm, mul_left_comm]]
              rw [EReal.coe_add]
  have htarget :
      SupportFunction.support_function_primal hull x =
        max ((((‖x‖[G] : ℝ)) : EReal)) (inner ℝ g x : EReal) := by
    rw [show hull = convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n)))) by rfl]
    rw [SupportFunction.support_function_primal_convexHull_union_apply,
      centeredMatrixEllipsoid_one_eq_affineEllipsoid,
      SupportFunction.primal_affineEllipsoid_zero_eq_norm G.1 G.2,
      SupportFunction.support_function_primal_singleton]
  have hmax_coe :
      (((max ‖x‖[G] (inner ℝ g x) : ℝ)) : EReal) =
        max ((((‖x‖[G] : ℝ)) : EReal)) (inner ℝ g x : EReal) := by
    by_cases hcompare : ‖x‖[G] ≤ inner ℝ g x
    · rw [max_eq_right hcompare, max_eq_right]
      exact_mod_cast hcompare
    · have hcompare' : inner ℝ g x ≤ ‖x‖[G] := le_of_not_ge hcompare
      rw [max_eq_left hcompare', max_eq_left]
      exact_mod_cast hcompare'
  have hreal :
      (((((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
        ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α, hUpdatedPos⟩]) : ℝ) : EReal) ≤
        max ((((‖x‖[G] : ℝ)) : EReal)) (inner ℝ g x : EReal) := by
    have hreal' :
        (((((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) * inner ℝ g x) +
          ‖x‖[⟨oneSidedRoundingUpdatedMatrix G g α, hUpdatedPos⟩]) : ℝ) : EReal) ≤
          (((max ‖x‖[G] (inner ℝ g x) : ℝ)) : EReal) := by
      exact_mod_cast oneSidedRoundingShiftedSupport_le_max G g x hr0 hα
    exact hreal'.trans_eq hmax_coe
  exact hsource.trans (htarget.symm ▸ hreal)

end
