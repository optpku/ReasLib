/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Convex
public import ReasLib.Analysis.Convex.Separation
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance potentials and Fenchel conjugacy

The distance potential of a set is half the difference between the squared
norm and the squared distance to the set. For a nonempty set in a real inner
product space, it is the supremum of the affine functions
`x ↦ ⟪y, x⟫ - ‖y‖² / 2` indexed by points `y` of the set, which gives
convexity. For a nonempty closed convex set in finite dimensions, the primal
Fenchel conjugate is half the squared norm plus the extended indicator
of the set.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 2 and 4.
-/

@[expose] public section

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E]

/-- The distance potential of a set in a normed additive commutative group is the function
`x ↦ (‖x‖² - Metric.infDist x C²) / 2`. -/
noncomputable def euclidean_distance_potential (C : Set E) : E → ℝ :=
  fun x ↦ (‖x‖ ^ 2 - infDist x C ^ 2) / 2

/-- Evaluating the distance potential gives half the difference between the squared norm and
the squared distance to the set. -/
@[simp] theorem euclidean_distance_potential_apply (C : Set E) (x : E) :
    euclidean_distance_potential C x = (‖x‖ ^ 2 - infDist x C ^ 2) / 2 :=
  rfl

/-- The distance potential of the empty set is the half squared norm. -/
@[simp] theorem euclidean_distance_potential_empty :
    euclidean_distance_potential (∅ : Set E) = fun x : E ↦ ‖x‖ ^ 2 / 2 := by
  funext x
  simp [euclidean_distance_potential]

/-- The distance potential at a point of the set is half the squared norm. -/
lemma euclideanDistancePotential_eq_halfNormSq_div_two_of_mem
    (C : Set E) {y : E} (hy : y ∈ C) :
    euclidean_distance_potential C y = ‖y‖ ^ 2 / 2 := by
  -- Collapse the distance term using `d(y, C) = 0` for `y ∈ C`.
  rw [euclidean_distance_potential_apply, Metric.infDist_zero_of_mem hy]
  ring

end

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtracting half the squared norm from an inner product gives half the difference of
the squared norm and squared distance. -/
private lemma affineValue_eq_half_norm_sq_sub_sqDist (x y : E) :
    inner ℝ y x - (‖y‖ ^ 2) / 2 = (‖x‖ ^ 2 - dist x y ^ 2) / 2 := by
  -- Expand the squared distance with the real polarization identity and simplify the affine term.
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]
  ring

/-- Each affine function indexed by a point of a set lies below its distance potential. -/
lemma affineValue_le_potential (C : Set E) (x y : E) (hy : y ∈ C) :
    inner ℝ y x - (‖y‖ ^ 2) / 2 ≤ euclidean_distance_potential C x := by
  -- Compare the witness distance with the minimal distance defining `infDist`.
  rw [euclidean_distance_potential_apply, affineValue_eq_half_norm_sq_sub_sqDist]
  have hd : infDist x C ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  have hdn : 0 ≤ infDist x C := Metric.infDist_nonneg
  have hyn : 0 ≤ dist x y := dist_nonneg
  nlinarith

/-- The inner product with a fixed vector minus half its squared norm preserves affine
combinations in the other variable. -/
private lemma affineValue_combo (u x z : E) (a b : ℝ) (hab : a + b = 1) :
    inner ℝ u (a • x + b • z) - (‖u‖ ^ 2) / 2 =
      a * (inner ℝ u x - (‖u‖ ^ 2) / 2) + b * (inner ℝ u z - (‖u‖ ^ 2) / 2) := by
  -- Expand the inner product across the convex combination and collapse the constant term with
  -- `a + b = 1`.
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

-- Proof sketch: expand `Metric.infDist` as the infimum of the distance function, use the identity
-- `‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ y x + ‖y‖ ^ 2`, and rewrite a constant minus an infimum
-- as the corresponding supremum.
/-- The distance-based potential agrees with the supremum of the affine functions
`x ↦ inner ℝ y x - ‖y‖² / 2` indexed by `y ∈ C`. -/
theorem euclidean_distance_potential_eq_sSup_affine (C : Set E) (hC : C.Nonempty) :
    euclidean_distance_potential C =
      fun x ↦ sSup ((fun y : E ↦ inner ℝ y x - (‖y‖ ^ 2) / 2) '' C) := by
  funext x
  let S : Set ℝ := (fun y : E ↦ inner ℝ y x - (‖y‖ ^ 2) / 2) '' C
  let pot : ℝ := euclidean_distance_potential C x
  have hS_nonempty : S.Nonempty := by
    rcases hC with ⟨y, hy⟩
    exact ⟨_, ⟨y, hy, rfl⟩⟩
  have hS_upper : ∀ z ∈ S, z ≤ pot := by
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    dsimp [pot]
    exact affineValue_le_potential C x y hy
  have hS_bdd : BddAbove S := ⟨pot, hS_upper⟩
  refine le_antisymm ?_ (csSup_le hS_nonempty hS_upper)
  -- Approximate `infDist x C` from above by an actual witness distance to reach the supremum.
  by_contra hpot
  let ε : ℝ := pot - sSup S
  let d : ℝ := infDist x C
  let δ : ℝ := min 1 (ε / (2 * (d + 1)))
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact sub_pos.mpr (lt_of_not_ge hpot)
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    exact Metric.infDist_nonneg
  have hδpos : 0 < δ := by
    dsimp [δ]
    refine lt_min zero_lt_one ?_
    have hd1 : 0 < d + 1 := by
      nlinarith
    have hden : 0 < 2 * (d + 1) := by
      nlinarith
    exact div_pos hεpos hden
  have hδle_one : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδle : δ ≤ ε / (2 * (d + 1)) := by
    dsimp [δ]
    exact min_le_right _ _
  have hdlt : d < d + δ := by
    nlinarith
  rcases (Metric.infDist_lt_iff (x := x) (s := C) (r := d + δ) hC).mp (by simpa [d] using hdlt) with
    ⟨y, hyC, hyr⟩
  have hδmul : 2 * (d + 1) * δ ≤ ε := by
    have hden : 0 < 2 * (d + 1) := by
      nlinarith
    have hmul : δ * (2 * (d + 1)) ≤ ε := (le_div_iff₀ hden).mp hδle
    nlinarith
  have hδbound : d * δ + δ ^ 2 / 2 < ε := by
    nlinarith
  have hy_lt : sSup S < inner ℝ y x - (‖y‖ ^ 2) / 2 := by
    have hyr' : dist x y < d + δ := by
      simpa [d] using hyr
    have hy_nonneg : 0 ≤ dist x y := dist_nonneg
    calc
      sSup S = pot - ε := by
        dsimp [ε]
        ring
      _ = (‖x‖ ^ 2 - d ^ 2) / 2 - ε := by
        dsimp [pot, d]
      _ < (‖x‖ ^ 2 - dist x y ^ 2) / 2 := by
        nlinarith
      _ = inner ℝ y x - (‖y‖ ^ 2) / 2 := by
        rw [affineValue_eq_half_norm_sq_sub_sqDist]
  exact (not_lt_of_ge (le_csSup hS_bdd ⟨y, hyC, rfl⟩)) hy_lt

/-- At each point, the distance potential of a nonempty set is the supremum of its indexed
affine functions. -/
@[simp] theorem euclidean_distance_potential_eq_sSup_affine_apply
    (C : Set E) (hC : C.Nonempty) (x : E) :
    euclidean_distance_potential C x =
      sSup ((fun y : E ↦ inner ℝ y x - (‖y‖ ^ 2) / 2) '' C) := by
  simpa using congrArg (fun f : E → ℝ ↦ f x) (euclidean_distance_potential_eq_sSup_affine C hC)

-- Proof sketch: if `C = ∅`, then `Metric.infDist x C = 0`, so the function is `x ↦ ‖x‖² / 2`,
-- which is convex. Otherwise rewrite with `euclidean_distance_potential_eq_sSup_affine`; each term
-- `x ↦ inner ℝ y x - ‖y‖² / 2` is affine, hence convex, and a pointwise supremum of such affine
-- functions is convex.
/-- For every subset `C` of a real inner product space, the function
`x ↦ (‖x‖² - d_C(x)²) / 2` is convex. -/
theorem euclidean_distance_potential_convex (C : Set E) :
    ConvexOn ℝ Set.univ (euclidean_distance_potential C) := by
  classical
  by_cases hC : C.Nonempty
  · refine ⟨convex_univ, ?_⟩
    intro x _ z _ a b ha hb hab
    let Sx : Set ℝ := (fun u : E ↦ inner ℝ u x - (‖u‖ ^ 2) / 2) '' C
    let Sz : Set ℝ := (fun u : E ↦ inner ℝ u z - (‖u‖ ^ 2) / 2) '' C
    let Smix : Set ℝ := (fun u : E ↦ inner ℝ u (a • x + b • z) - (‖u‖ ^ 2) / 2) '' C
    have hSx_bdd : BddAbove Sx := by
      refine ⟨euclidean_distance_potential C x, ?_⟩
      intro r hr
      rcases hr with ⟨u, huC, rfl⟩
      exact affineValue_le_potential C x u huC
    have hSz_bdd : BddAbove Sz := by
      refine ⟨euclidean_distance_potential C z, ?_⟩
      intro r hr
      rcases hr with ⟨u, huC, rfl⟩
      exact affineValue_le_potential C z u huC
    have hSmix_nonempty : Smix.Nonempty := by
      rcases hC with ⟨u, huC⟩
      exact ⟨_, ⟨u, huC, rfl⟩⟩
    -- Rewrite all three evaluations by the affine-supremum formula and bound witnesses one by one.
    rw [euclidean_distance_potential_eq_sSup_affine_apply C hC,
      euclidean_distance_potential_eq_sSup_affine_apply C hC,
      euclidean_distance_potential_eq_sSup_affine_apply C hC]
    change sSup Smix ≤ a * sSup Sx + b * sSup Sz
    refine csSup_le hSmix_nonempty ?_
    intro r hr
    rcases hr with ⟨u, huC, rfl⟩
    change inner ℝ u (a • x + b • z) - (‖u‖ ^ 2) / 2 ≤ a * sSup Sx + b * sSup Sz
    rw [affineValue_combo u x z a b hab]
    have hx_le : inner ℝ u x - (‖u‖ ^ 2) / 2 ≤ sSup Sx :=
      le_csSup hSx_bdd ⟨u, huC, rfl⟩
    have hz_le : inner ℝ u z - (‖u‖ ^ 2) / 2 ≤ sSup Sz :=
      le_csSup hSz_bdd ⟨u, huC, rfl⟩
    nlinarith
  · have hEmpty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC
    -- The empty-set potential is the half squared norm, whose convexity was isolated above.
    simpa [hEmpty] using (half_norm_sq_convexOn_univ (E := E))


/-- Along a direction whose inner products with a nonempty set are strictly below `α`,
the distance potential grows at most linearly with slope `α` for nonnegative scalars. -/
lemma euclideanDistancePotential_smul_le_of_strictUpperBound
    (C : Set E) (hC_nonempty : C.Nonempty) (u : E) (α t : ℝ)
    (huC : ∀ c ∈ C, inner ℝ c u < α) (ht : 0 ≤ t) :
    euclidean_distance_potential C (t • u) ≤ t * α := by
  -- Rewrite the potential as a supremum of affine witnesses and bound each witness separately.
  rw [euclidean_distance_potential_eq_sSup_affine_apply C hC_nonempty]
  refine csSup_le ?_ ?_
  · rcases hC_nonempty with ⟨c, hc⟩
    exact ⟨_, ⟨c, hc, rfl⟩⟩
  · intro z hz
    rcases hz with ⟨c, hc, rfl⟩
    change inner ℝ c (t • u) - (‖c‖ ^ 2) / 2 ≤ t * α
    rw [real_inner_smul_right]
    have hcα : inner ℝ c u ≤ α := (huC c hc).le
    have hsq : 0 ≤ ‖c‖ ^ 2 / 2 := by positivity
    nlinarith

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The primal Fenchel conjugate of the distance potential of a nonempty closed convex set
in a finite-dimensional real inner product space is half the squared norm plus its extended
indicator. -/
theorem conjugate_euclideanDistancePotential_eq
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    conjugate_function_primal (fun x ↦ (euclidean_distance_potential C x : EReal)) =
      fun y ↦ (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y := by
  funext y
  by_cases hy : y ∈ C
  · -- On `C`, the indicator vanishes, so the conjugate is the finite quadratic term.
    rw [conjugate_function_primal_apply, conjugate_function_apply, extendedIndicator_of_mem hy]
    simp only [add_zero]
    apply le_antisymm
    · refine sSup_le ?_
      intro z hz
      rcases hz with ⟨x, rfl⟩
      -- Each affine witness is bounded above by the quadratic value at `y`.
      have hreal : inner ℝ y x - euclidean_distance_potential C x ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
        have hpot := affineValue_le_potential C x y hy
        nlinarith
      simpa [InnerProductSpace.toDualMap_apply_apply] using
        (show (((inner ℝ y x - euclidean_distance_potential C x : ℝ) : EReal)) ≤
            (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) from by
          exact_mod_cast hreal)
    · -- Evaluating the supremum at `x = y` gives the matching lower bound.
      have hyReal :
          (1 / 2 : ℝ) * ‖y‖ ^ 2 = inner ℝ y y - euclidean_distance_potential C y := by
        rw [real_inner_self_eq_norm_sq, euclideanDistancePotential_eq_halfNormSq_div_two_of_mem C hy]
        ring
      have hyEReal :
          ((((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) =
            (((InnerProductSpace.toDualMap ℝ E y y : ℝ) : EReal) -
              (euclidean_distance_potential C y : EReal)) := by
        exact_mod_cast hyReal
      rw [hyEReal]
      exact le_sSup ⟨y, rfl⟩
  · -- Outside `C`, a separating direction produces witnesses with arbitrarily large value.
    obtain ⟨u, α, huC, huy⟩ := existsStrictSeparatingInner C hC_closed hC_convex hy
    rw [conjugate_function_primal_apply, conjugate_function_apply, extendedIndicator_of_not_mem hy]
    rw [EReal.coe_add_top]
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    let gap : ℝ := inner ℝ y u - α
    have hgap : 0 < gap := by
      dsimp [gap]
      linarith
    -- Scale the separating direction until its linear gain dominates the prescribed bound `r`.
    obtain ⟨n, hn⟩ := exists_nat_gt (r / gap)
    have hlarge : r < (n : ℝ) * gap := by
      have hmul : (r / gap) * gap < (n : ℝ) * gap := by
        exact mul_lt_mul_of_pos_right hn hgap
      have hgap_ne : gap ≠ 0 := ne_of_gt hgap
      simpa [div_eq_mul_inv, mul_assoc, hgap_ne] using hmul
    have hscaled :
        euclidean_distance_potential C ((n : ℝ) • u) ≤ (n : ℝ) * α :=
      euclideanDistancePotential_smul_le_of_strictUpperBound C hC_nonempty u α (n : ℝ) huC
        (by positivity)
    have hwitness :
        ((((n : ℝ) * gap : ℝ) : EReal)) ≤
          (((InnerProductSpace.toDualMap ℝ E y) ((n : ℝ) • u) : EReal) -
            (euclidean_distance_potential C ((n : ℝ) • u) : EReal)) := by
      -- The scaled separating gap beats the potential's linear upper bound on the same ray.
      have hreal :
          (n : ℝ) * gap ≤
            inner ℝ y ((n : ℝ) • u) - euclidean_distance_potential C ((n : ℝ) • u) := by
        have hsub :
            inner ℝ y ((n : ℝ) • u) - (n : ℝ) * α ≤
              inner ℝ y ((n : ℝ) • u) - euclidean_distance_potential C ((n : ℝ) • u) :=
          sub_le_sub_left hscaled _
        have hleft :
            (n : ℝ) * gap = inner ℝ y ((n : ℝ) • u) - (n : ℝ) * α := by
          dsimp [gap]
          rw [real_inner_smul_right]
          ring
        rw [hleft]
        exact hsub
      have hrealEReal :
          ((((n : ℝ) * gap : ℝ) : EReal)) ≤
            (((inner ℝ y ((n : ℝ) • u) -
                euclidean_distance_potential C ((n : ℝ) • u) : ℝ) : EReal)) := by
        exact_mod_cast hreal
      simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_smul_right] using hrealEReal
    exact lt_of_lt_of_le
      (by exact_mod_cast hlarge)
      (le_trans hwitness (le_sSup ⟨(n : ℝ) • u, rfl⟩))

/-- At every point, the primal Fenchel conjugate of the distance potential of a nonempty
closed convex set in a finite-dimensional real inner product space equals half the squared norm
plus the extended indicator. -/
theorem conjugate_euclideanDistancePotential_apply
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (y : E) :
    conjugate_function_primal (fun x ↦ (euclidean_distance_potential C x : EReal)) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y := by
  simpa using congrArg (fun f : E → EReal ↦ f y)
    (conjugate_euclideanDistancePotential_eq
      C hC_nonempty hC_closed hC_convex)

end

end
