/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Convexity of norms and squared norms

On a real normed space the squared norm is convex, its negative is concave,
and the distance between two points is jointly convex. On a nontrivial space,
the norm function is neither linear nor strictly convex, and it has no uniform
convexity modulus positive at every nonzero argument.

A global quadratic supporting bound at every point implies strong convexity.
Pullback along a norm-preserving linear map retains the same strong convexity
modulus.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 2 and 5.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapters 8 and 10.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 6.
-/

@[expose] public section

universe u

/-- The squared norm is convex on a real seminormed space, by convexity and nonnegativity
of the norm. -/
theorem convexOn_univ_norm_sq {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ (Set.univ : Set E) (fun x ↦ ‖x‖ ^ 2) :=
  (convexOn_univ_norm : ConvexOn ℝ (Set.univ : Set E) (fun x ↦ ‖x‖)).pow
    (fun x _ ↦ norm_nonneg x) 2

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real-valued norm fails to be linear on a nontrivial real normed space, since it
takes equal values on a nonzero vector and its negative. -/
theorem not_isLinearMap_norm [Nontrivial E] : ¬ IsLinearMap ℝ (norm : E → ℝ) := by
  intro hlinear
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hmap : ‖x‖ = (-1 : ℝ) * ‖x‖ := by
    simpa [smul_eq_mul] using hlinear.map_smul (-1 : ℝ) x
  have hnorm : ‖x‖ = 0 := by
    linarith [hmap]
  exact hx (norm_eq_zero.mp hnorm)

/-- The half squared norm is convex on a real normed space. -/
lemma half_norm_sq_convexOn_univ :
    ConvexOn ℝ Set.univ (fun x : E ↦ (‖x‖ ^ 2) / 2) := by
  simpa [one_div, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (convexOn_univ_norm_sq (E := E)).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)

/-- The norm function is not strictly convex on the whole space of a nontrivial real normed vector
space. -/
theorem norm_not_strictConvexOn_univ [Nontrivial E] :
    ¬ StrictConvexOn ℝ (Set.univ : Set E) (norm : E → ℝ) := by
  intro hstrict
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hlt :
      ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (0 : E)‖ <
        (1 / 2 : ℝ) • ‖x‖ + (1 / 2 : ℝ) • ‖(0 : E)‖ :=
    hstrict.2 (by simp) (by simp) hx (by norm_num) (by norm_num) (by norm_num)
  -- Homogeneity and the norm of zero give equality along the segment from zero to x.
  have hleft :
      ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (0 : E)‖ = (1 / 2 : ℝ) * ‖x‖ := by
    rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hright :
      (1 / 2 : ℝ) • ‖x‖ + (1 / 2 : ℝ) • ‖(0 : E)‖ = (1 / 2 : ℝ) * ‖x‖ := by
    simp [smul_eq_mul]
  rw [hleft, hright] at hlt
  exact lt_irrefl _ hlt

/-- On a nontrivial real normed space, the norm admits no modulus of uniform convexity on
the whole space that is positive at every nonzero real argument. Such a modulus would imply
strict convexity of the norm on the whole space. -/
theorem norm_not_uniformConvexOn_univ [Nontrivial E] :
    ¬ ∃ φ : ℝ → ℝ,
      (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < φ r) ∧ UniformConvexOn (Set.univ : Set E) φ (norm : E → ℝ) := by
  rintro ⟨φ, hφ, hunif⟩
  exact norm_not_strictConvexOn_univ (hunif.strictConvexOn fun r hr ↦ hφ (r := r) hr)

end

noncomputable section

@[expose] public section

/-- The negative half squared norm is the real-valued function `x ↦ -‖x‖² / 2`. -/
def negative_half_norm_sq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ℝ := -(‖x‖ ^ 2 / 2)

/-- The negative half squared norm is concave on every real normed space. -/
theorem negative_half_norm_sq_concaveOn_univ {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ConcaveOn ℝ Set.univ (negative_half_norm_sq (E := E)) := by
  rw [← neg_convexOn_iff]
  change ConvexOn ℝ Set.univ (fun x : E ↦ -negative_half_norm_sq x)
  simpa [negative_half_norm_sq, one_div, div_eq_mul_inv, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc] using (half_norm_sq_convexOn_univ (E := E))

end

@[expose] public section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of the difference is jointly convex on the product of a real normed space
with itself. -/
theorem convexOn_univ_norm_sub_pair :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖p.1 - p.2‖) := by
  let g : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E - LinearMap.snd ℝ E E
  exact (convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : E → ℝ)).comp_linearMap g

/-- Metric distance is jointly convex on the product of a real normed space with itself. -/
theorem convexOn_univ_dist_pair :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ dist p.1 p.2) := by
  simpa only [dist_eq_norm] using (convexOn_univ_norm_sub_pair (E := E))

end

public section

/-- The displacements from a barycenter to its endpoints are scalar multiples of the chord. -/
private theorem barycenterDisplacement_eq_smul_sub
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a + b = 1) (x y : F) :
    x - (a • x + b • y) = b • (x - y) ∧
      y - (a • x + b • y) = a • (y - x) := by
  constructor
  · -- Normalize the first displacement by rewriting the second barycentric coefficient as `1 - a`.
    have hb : b = 1 - a := by
      linarith
    rw [hb]
    module
  · -- Normalize the second displacement symmetrically by rewriting the first coefficient.
    have ha : a = 1 - b := by
      linarith
    rw [ha]
    module

/-- The weighted squared distances from a barycenter to its endpoints equal the squared
chord length times the product of the weights. -/
private theorem weightedBarycenterChordNormSq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : F) :
    a * ‖x - (a • x + b • y)‖ ^ (2 : ℕ) + b * ‖y - (a • x + b • y)‖ ^ (2 : ℕ) =
      a * b * ‖x - y‖ ^ (2 : ℕ) := by
  -- First rewrite both endpoint displacements into scalar multiples of the same chord.
  obtain ⟨hx, hy⟩ := barycenterDisplacement_eq_smul_sub hab x y
  rw [hx, hy, norm_smul, norm_smul]
  simp only [pow_two, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, norm_sub_rev]
  -- Then collect the scalar coefficients into the expected `a * b` factor.
  have hab' : a * b * b + a * a * b = a * b := by
    calc
      a * b * b + a * a * b = a * b * (a + b) := by
        ring
      _ = a * b := by
        rw [hab, mul_one]
  calc
    a * (b * ‖x - y‖ * (b * ‖x - y‖)) + b * (a * ‖x - y‖ * (a * ‖x - y‖)) =
        (a * b * b + a * a * b) * (‖x - y‖ * ‖x - y‖) := by
          ring
    _ = a * b * (‖x - y‖ * ‖x - y‖) := by
          rw [hab']

/-- The weighted differences between a linear functional at the endpoints and at their
barycenter sum to zero. -/
private theorem weightedSupportDifference_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a + b = 1) (gz : StrongDual ℝ F) (x y : F) :
    a * (gz x - gz (a • x + b • y)) + b * (gz y - gz (a • x + b • y)) = 0 := by
  -- Expand the barycenter evaluation once and then collect the scalar coefficients.
  have hgz :
      gz (a • x + b • y) = a * gz x + b * gz y := by
    simp [map_add, map_smul, smul_eq_mul]
  calc
    a * (gz x - gz (a • x + b • y)) + b * (gz y - gz (a • x + b • y)) =
        a * gz x + b * gz y - (a + b) * gz (a • x + b • y) := by
          ring
    _ = a * gz x + b * gz y - gz (a • x + b • y) := by rw [hab, one_mul]
    _ = 0 := by rw [hgz, sub_self]

/-- If at every point a continuous linear functional gives a global quadratic lower bound
with coefficient `σ / 2`, then the function is globally `σ`-strongly convex. -/
theorem strongConvexOn_univ_of_supportLowerBound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : ℝ} {f : F → ℝ}
    (hsupport :
      ∀ x : F, ∃ gx : StrongDual ℝ F, ∀ y : F,
        f y ≥ f x + gx (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) :
    StrongConvexOn Set.univ σ f := by
  -- At the barycenter the supporting linear terms cancel, and the quadratic terms
  -- combine into a multiple of the squared chord length.
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z : F := a • x + b • y
  obtain ⟨gz, hgz⟩ := hsupport z
  have hx :
      a * (f z + gz (x - z) + (σ / 2) * ‖x - z‖ ^ (2 : ℕ)) ≤ a * f x := by
    exact mul_le_mul_of_nonneg_left (hgz x) ha
  have hy :
      b * (f z + gz (y - z) + (σ / 2) * ‖y - z‖ ^ (2 : ℕ)) ≤ b * f y := by
    exact mul_le_mul_of_nonneg_left (hgz y) hb
  have hsum :
      a * (f z + gz (x - z) + (σ / 2) * ‖x - z‖ ^ (2 : ℕ)) +
          b * (f z + gz (y - z) + (σ / 2) * ‖y - z‖ ^ (2 : ℕ)) ≤
        a * f x + b * f y := by
    exact add_le_add hx hy
  have hcancel :
      a * gz (x - z) + b * gz (y - z) = 0 := by
    -- Rewrite the two support evaluations into the exact scalar-output normal form handled above.
    simpa [z, map_sub, smul_eq_mul, mul_add, add_mul, sub_eq_add_neg,
      mul_assoc, mul_left_comm, mul_comm] using
      weightedSupportDifference_eq_zero hab gz x y
  have hquad :
      a * ‖x - z‖ ^ (2 : ℕ) + b * ‖y - z‖ ^ (2 : ℕ) = a * b * ‖x - y‖ ^ (2 : ℕ) := by
    simpa [z] using weightedBarycenterChordNormSq ha hb hab x y
  have hpack :
      a * (f z + gz (x - z) + (σ / 2) * ‖x - z‖ ^ (2 : ℕ)) +
          b * (f z + gz (y - z) + (σ / 2) * ‖y - z‖ ^ (2 : ℕ)) =
        f z + (σ / 2) * (a * ‖x - z‖ ^ (2 : ℕ) + b * ‖y - z‖ ^ (2 : ℕ)) := by
    calc
      a * (f z + gz (x - z) + (σ / 2) * ‖x - z‖ ^ (2 : ℕ)) +
          b * (f z + gz (y - z) + (σ / 2) * ‖y - z‖ ^ (2 : ℕ)) =
          a * f z + b * f z + (a * gz (x - z) + b * gz (y - z)) +
            (σ / 2) * (a * ‖x - z‖ ^ (2 : ℕ) + b * ‖y - z‖ ^ (2 : ℕ)) := by
              ring
      _ = a * f z + b * f z + (σ / 2) * (a * ‖x - z‖ ^ (2 : ℕ) + b * ‖y - z‖ ^ (2 : ℕ)) := by
            rw [hcancel, add_zero]
      _ = (a + b) * f z + (σ / 2) * (a * ‖x - z‖ ^ (2 : ℕ) + b * ‖y - z‖ ^ (2 : ℕ)) := by
            ring
      _ = f z + (σ / 2) * (a * ‖x - z‖ ^ (2 : ℕ) + b * ‖y - z‖ ^ (2 : ℕ)) := by
            rw [hab, one_mul]
  have hmain :
      f z + (σ / 2) * (a * ‖x - z‖ ^ (2 : ℕ) + b * ‖y - z‖ ^ (2 : ℕ)) ≤
        a * f x + b * f y := by
    rw [← hpack]
    exact hsum
  have htarget :
      f z ≤ a * f x + b * f y - a * b * ((σ / 2) * ‖x - y‖ ^ (2 : ℕ)) := by
    rw [hquad] at hmain
    nlinarith
  simpa [StrongConvexOn, z, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using htarget

/-- Global strong convexity pulls back with the same modulus along a norm-preserving
linear map between real normed spaces. -/
theorem strongConvexOn_comp_of_normPreservingLinearMap
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {σ : ℝ} {g : G → ℝ} (A : F →ₗ[ℝ] G)
    (hA : ∀ z : F, ‖A z‖ = ‖z‖)
    (hg : StrongConvexOn Set.univ σ g) :
    StrongConvexOn Set.univ σ (fun x : F ↦ g (A x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- Apply strong convexity on the image points and then rewrite the barycenter/chord by linearity.
  have hmain :=
    hg.2 (show A x ∈ Set.univ by simp) (show A y ∈ Set.univ by simp) ha hb hab
  have hnorm : ‖A x - A y‖ = ‖x - y‖ := by
    rw [← map_sub, hA (x - y)]
  simpa [smul_eq_mul, map_add, map_smul, hnorm, mul_assoc, mul_left_comm, mul_comm] using hmain

end
