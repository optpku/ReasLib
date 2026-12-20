/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rays and affine hulls of tableau relaxations

The tableau equations determine the basic coordinates from the nonbasic ones.
The point with all nonbasic coordinates zero is the base point, and each nonbasic
coordinate gives one ray. The relaxation consists of the base point plus
nonnegative combinations of these rays. Arbitrary real combinations give its
affine hull, whose dimension equals the number of nonbasic coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.1.
-/

@[expose] public section

open scoped BigOperators

namespace ReasLib.Tableau

variable {B N : Type}

section Relaxation

variable [Fintype N]

/-- The tableau relaxation `P(B)`, where the basic coordinates satisfy the
tableau equations and the nonbasic coordinates are nonnegative. -/
def relaxation
    (abar : B → N → ℝ)
    (bbar : B → ℝ) : Set (Sum B N → ℝ) :=
  {x |
    (∀ i : B, x (Sum.inl i) = bbar i - ∑ j : N, abar i j * x (Sum.inr j)) ∧
      ∀ j : N, 0 ≤ x (Sum.inr j)}

/-- Membership in `relaxation abar bbar` is exactly the
tableau equation system on the basic block together with nonnegativity on the nonbasic block. -/
@[simp] theorem mem_relaxation_iff
    (abar : B → N → ℝ)
    (bbar : B → ℝ)
    (x : Sum B N → ℝ) :
    x ∈ relaxation abar bbar ↔
      (∀ i : B, x (Sum.inl i) = bbar i - ∑ j : N, abar i j * x (Sum.inr j)) ∧
        ∀ j : N, 0 ≤ x (Sum.inr j) :=
  Iff.rfl

end Relaxation

/-- The tableau ray `r̄^j` attached to the nonbasic index `j`. -/
noncomputable def ray
    (abar : B → N → ℝ)
    (j : N) : Sum B N → ℝ :=
  Sum.elim (fun i ↦ -abar i j) <|
    let _ : DecidableEq N := Classical.decEq N
    Pi.single j (1 : ℝ)

/-- On a basic coordinate `i ∈ B`, the ray `ray abar j` has value `-abar i j`. -/
@[simp] theorem ray_apply_inl
    (abar : B → N → ℝ)
    (j : N)
    (i : B) :
    ray abar j (Sum.inl i) = -abar i j :=
  rfl

/-- On the distinguished nonbasic coordinate `j`, the ray `ray abar j` has value `1`. -/
@[simp] theorem ray_apply_inr_self
    (abar : B → N → ℝ)
    (j : N) :
    ray abar j (Sum.inr j) = 1 :=
  by
    classical
    simp [ray]

/-- On any other nonbasic coordinate `j' ≠ j`, the ray `ray abar j` vanishes. -/
@[simp] theorem ray_apply_inr_of_ne
    (abar : B → N → ℝ)
    (j j' : N)
    (hj' : j' ≠ j) :
    ray abar j (Sum.inr j') = 0 := by
  classical
  simp [ray, hj']

/-- The tableau rays `r̄^j`, indexed by `j ∈ N`, are linearly independent. -/
theorem linearIndependent_ray
    (abar : B → N → ℝ) :
    LinearIndependent ℝ (ray abar) := by
  classical
  -- Evaluate any finite dependence relation at the matching nonbasic coordinate.
  refine linearIndependent_iff'.2 ?_
  intro s g hg j hj
  have hsum :
      ∑ i ∈ s, g i * ray abar i (Sum.inr j) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply] using
      congrArg (fun x : Sum B N → ℝ ↦ x (Sum.inr j)) hg
  have hsplit :
      g j * ray abar j (Sum.inr j) +
          ∑ i ∈ s.erase j, g i * ray abar i (Sum.inr j) = 0 := by
    simpa [Finset.sum_insert, hj] using hsum
  have htail :
      ∑ i ∈ s.erase j, g i * ray abar i (Sum.inr j) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hij : i ≠ j := Finset.mem_erase.1 hi |>.1
    have hzero : ray abar i (Sum.inr j) = 0 :=
      ray_apply_inr_of_ne abar i j hij.symm
    simp [hzero]
  have hjself : ray abar j (Sum.inr j) = 1 :=
    ray_apply_inr_self abar j
  rw [htail, hjself, mul_one, add_zero] at hsplit
  exact hsplit

section Geometry

variable [Fintype N]

/-- The tableau apex with basic coordinates `b̄` and nonbasic coordinates
`0`. -/
def basePoint
    (bbar : B → ℝ) : Sum B N → ℝ :=
  Sum.elim bbar (fun _ ↦ 0)

/-- On a basic coordinate, a linear combination of tableau rays is the
negative tableau row applied to the coefficient vector. -/
theorem sum_smul_ray_apply_inl
    (abar : B → N → ℝ)
    (μ : N → ℝ)
    (i : B) :
    (∑ j : N, μ j • ray abar j) (Sum.inl i) = -∑ j : N, abar i j * μ j := by
  -- Evaluate each ray on the basic coordinate and factor out the common minus sign.
  rw [Finset.sum_apply]
  calc
    ∑ j : N, (μ j • ray abar j) (Sum.inl i)
        = ∑ j : N, -(abar i j * μ j) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [Pi.smul_apply, smul_eq_mul, ray_apply_inl, mul_comm]
    _ = -∑ j : N, abar i j * μ j := by
          rw [← Finset.sum_neg_distrib]

/-- On a nonbasic coordinate, a linear combination of tableau rays
recovers the corresponding coefficient. -/
theorem sum_smul_ray_apply_inr
    (abar : B → N → ℝ)
    (μ : N → ℝ)
    (j : N) :
    (∑ j' : N, μ j' • ray abar j') (Sum.inr j) = μ j := by
  classical
  -- The tableau rays are the standard basis on the nonbasic block.
  rw [Finset.sum_apply]
  have hterm :
      ∀ k : N, (μ k • ray abar k) (Sum.inr j) = if k = j then μ j else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp [ray, Pi.smul_apply, smul_eq_mul]
    · simp [ray, Pi.smul_apply, smul_eq_mul, hk]
  simp_rw [hterm]
  simp

-- The exposed affine hull uses this private theorem in its closure field.
set_option backward.privateInPublic true in
/-- The tableau equations are preserved by affine combinations of points satisfying them. -/
private theorem tableauEquations_smul_vsub_vadd
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    ∀ ⦃c : ℝ⦄ ⦃x₁ x₂ x₃ : Sum B N → ℝ⦄,
      (∀ i : B, x₁ (Sum.inl i) = bbar i - ∑ j : N, abar i j * x₁ (Sum.inr j)) →
      (∀ i : B, x₂ (Sum.inl i) = bbar i - ∑ j : N, abar i j * x₂ (Sum.inr j)) →
      (∀ i : B, x₃ (Sum.inl i) = bbar i - ∑ j : N, abar i j * x₃ (Sum.inr j)) →
      ∀ i : B,
        (c • (x₁ -ᵥ x₂) +ᵥ x₃) (Sum.inl i) =
          bbar i - ∑ j : N, abar i j * ((c • (x₁ -ᵥ x₂) +ᵥ x₃) (Sum.inr j)) := by
  intro c x₁ x₂ x₃ hx₁ hx₂ hx₃ i
  -- Expand the tableau equations on each basic coordinate and use linearity of the finite sum.
  have hx₁i := hx₁ i
  have hx₂i := hx₂ i
  have hx₃i := hx₃ i
  have hsum :
      ∑ j : N, abar i j * ((c • (x₁ -ᵥ x₂) +ᵥ x₃) (Sum.inr j)) =
        c * (∑ j : N, abar i j * x₁ (Sum.inr j) - ∑ j : N, abar i j * x₂ (Sum.inr j)) +
          ∑ j : N, abar i j * x₃ (Sum.inr j) := by
    -- Normalize the nonbasic coordinates before distributing the finite sum.
    have hcoord :
        ∀ j : N,
          ((c • (x₁ -ᵥ x₂) +ᵥ x₃) (Sum.inr j)) =
            c * (x₁ (Sum.inr j) - x₂ (Sum.inr j)) + x₃ (Sum.inr j) := by
      intro j
      simp [Pi.smul_apply, vsub_eq_sub, vadd_eq_add]
    have hmul₁ :
        ∑ j : N, abar i j * (c * x₁ (Sum.inr j)) =
          c * ∑ j : N, abar i j * x₁ (Sum.inr j) := by
      calc
        ∑ j : N, abar i j * (c * x₁ (Sum.inr j))
            = ∑ j : N, c * (abar i j * x₁ (Sum.inr j)) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                ring
        _ = c * ∑ j : N, abar i j * x₁ (Sum.inr j) := by
              rw [← Finset.mul_sum]
    have hmul₂ :
        ∑ j : N, abar i j * (c * x₂ (Sum.inr j)) =
          c * ∑ j : N, abar i j * x₂ (Sum.inr j) := by
      calc
        ∑ j : N, abar i j * (c * x₂ (Sum.inr j))
            = ∑ j : N, c * (abar i j * x₂ (Sum.inr j)) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                ring
        _ = c * ∑ j : N, abar i j * x₂ (Sum.inr j) := by
              rw [← Finset.mul_sum]
    calc
      ∑ j : N, abar i j * ((c • (x₁ -ᵥ x₂) +ᵥ x₃) (Sum.inr j))
          = ∑ j : N, abar i j * (c * (x₁ (Sum.inr j) - x₂ (Sum.inr j)) + x₃ (Sum.inr j)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hcoord]
      _ = ∑ j : N, abar i j * (c * x₁ (Sum.inr j)) -
            ∑ j : N, abar i j * (c * x₂ (Sum.inr j)) +
            ∑ j : N, abar i j * x₃ (Sum.inr j) := by
              simp_rw [mul_add, mul_sub]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = c * ∑ j : N, abar i j * x₁ (Sum.inr j) -
            c * ∑ j : N, abar i j * x₂ (Sum.inr j) +
            ∑ j : N, abar i j * x₃ (Sum.inr j) := by
              rw [hmul₁, hmul₂]
      _ = c * (∑ j : N, abar i j * x₁ (Sum.inr j) -
            ∑ j : N, abar i j * x₂ (Sum.inr j)) +
            ∑ j : N, abar i j * x₃ (Sum.inr j) := by
              ring
  have hvadd_apply :
      (c • (x₁ -ᵥ x₂) +ᵥ x₃) (Sum.inl i) =
        c * (x₁ (Sum.inl i) - x₂ (Sum.inl i)) + x₃ (Sum.inl i) := by
    simp [Pi.smul_apply, vsub_eq_sub, vadd_eq_add]
  rw [hvadd_apply, hx₁i, hx₂i, hx₃i, hsum]
  ring

-- Preserve reduction of the carrier while referring to the private closure proof.
set_option backward.privateInPublic true in
/-- The affine hull defined by the tableau equations
`x_i = b̄_i - ∑ j ∈ N, ā_{ij} x_j` for `i ∈ B`. -/
def affineHull
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    AffineSubspace ℝ (Sum B N → ℝ) where
  carrier :=
    {x : Sum B N → ℝ |
      ∀ i : B, x (Sum.inl i) = bbar i - ∑ j : N, abar i j * x (Sum.inr j)}
  smul_vsub_vadd_mem' c _ _ _ h₁ h₂ h₃ :=
    tableauEquations_smul_vsub_vadd abar bbar (c := c) h₁ h₂ h₃

/-- Membership in `affineHull abar bbar` is exactly the tableau equation system on the
basic coordinates. -/
@[simp] theorem mem_affineHull_iff
    (abar : B → N → ℝ)
    (bbar : B → ℝ)
    (x : Sum B N → ℝ) :
    x ∈ affineHull abar bbar ↔
      ∀ i : B, x (Sum.inl i) = bbar i - ∑ j : N, abar i j * x (Sum.inr j) :=
  Iff.rfl

/-- Every point of the tableau relaxation lies in the affine hull cut out by the tableau
equations. -/
theorem relaxation_subset_affineHull
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    relaxation abar bbar ⊆ affineHull abar bbar := by
  intro x hx
  simpa using ((mem_relaxation_iff abar bbar x).1 hx).1

/-- A tableau-feasible point is exactly the apex plus a nonnegative
combination of the tableau rays. -/
theorem mem_relaxation_iff_exists_nonneg_rayCombination
    (abar : B → N → ℝ)
    (bbar : B → ℝ)
    (x : Sum B N → ℝ) :
    x ∈ relaxation abar bbar ↔
      ∃ μ : N → ℝ, (∀ j : N, 0 ≤ μ j) ∧
        x = basePoint bbar + ∑ j : N, μ j • ray abar j := by
  constructor
  · intro hx
    -- Use the nonbasic coordinates of `x` as the ray coefficients.
    refine ⟨fun j ↦ x (Sum.inr j), hx.2, ?_⟩
    ext z
    cases z with
    | inl i =>
        have hxi := hx.1 i
        have hrepr :
            (((basePoint bbar + ∑ j : N, x (Sum.inr j) • ray abar j) :
              Sum B N → ℝ) (Sum.inl i)) =
              bbar i - ∑ j : N, abar i j * x (Sum.inr j) := by
          simp [basePoint, sub_eq_add_neg, mul_comm]
        exact hxi.trans hrepr.symm
    | inr j =>
        simpa [basePoint] using
          (sum_smul_ray_apply_inr (abar := abar) (μ := fun j ↦ x (Sum.inr j)) (j := j)).symm
  · rintro ⟨μ, hμ, rfl⟩
    -- The apex-plus-rays normal form directly gives the tableau equations and nonnegativity.
    have hnonbasic :
        ∀ j : N,
          (((basePoint bbar + ∑ j' : N, μ j' • ray abar j') :
            Sum B N → ℝ) (Sum.inr j)) = μ j := by
      intro j
      simpa [basePoint] using
        (sum_smul_ray_apply_inr (abar := abar) (μ := μ) (j := j))
    constructor
    · intro i
      have hbasic :
          (((basePoint bbar + ∑ j : N, μ j • ray abar j) :
            Sum B N → ℝ) (Sum.inl i)) =
            bbar i - ∑ j : N, abar i j * μ j := by
        simp [basePoint, sub_eq_add_neg, mul_comm]
      simpa [hnonbasic] using hbasic
    · intro j
      simpa [hnonbasic j] using hμ j

/-- The affine hull equations are equivalent to an unrestricted
combination of the tableau rays based at the apex. -/
theorem mem_affineHull_iff_exists_rayCombination
    (abar : B → N → ℝ)
    (bbar : B → ℝ)
    (x : Sum B N → ℝ) :
    x ∈ affineHull abar bbar ↔
      ∃ μ : N → ℝ, x = basePoint bbar + ∑ j : N, μ j • ray abar j := by
  constructor
  · intro hx
    -- The free nonbasic coordinates again provide the ray coefficients.
    refine ⟨fun j ↦ x (Sum.inr j), ?_⟩
    ext z
    cases z with
    | inl i =>
        have hxi := hx i
        have hrepr :
            (((basePoint bbar + ∑ j : N, x (Sum.inr j) • ray abar j) :
              Sum B N → ℝ) (Sum.inl i)) =
              bbar i - ∑ j : N, abar i j * x (Sum.inr j) := by
          simp [basePoint, sub_eq_add_neg, mul_comm]
        exact hxi.trans hrepr.symm
    | inr j =>
        simpa [basePoint] using
          (sum_smul_ray_apply_inr (abar := abar) (μ := fun j ↦ x (Sum.inr j)) (j := j)).symm
  · rintro ⟨μ, rfl⟩
    -- The same coordinate computation shows that every apex-plus-rays point satisfies the
    -- defining affine equations.
    have hnonbasic :
        ∀ j : N,
          (((basePoint bbar + ∑ j' : N, μ j' • ray abar j') :
            Sum B N → ℝ) (Sum.inr j)) = μ j := by
      intro j
      simpa [basePoint] using
        (sum_smul_ray_apply_inr (abar := abar) (μ := μ) (j := j))
    intro i
    have hbasic :
        (((basePoint bbar + ∑ j : N, μ j • ray abar j) :
          Sum B N → ℝ) (Sum.inl i)) =
          bbar i - ∑ j : N, abar i j * μ j := by
      simp [basePoint, sub_eq_add_neg, mul_comm]
    simpa [hnonbasic] using hbasic

/-- The equation-defined affine hull is the affine subspace through the
tableau apex with direction spanned by the tableau rays. -/
theorem affineHull_eq_mk'_span_ray
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    affineHull abar bbar =
      AffineSubspace.mk' (basePoint bbar)
        (Submodule.span ℝ (Set.range (ray abar))) := by
  ext x
  -- Match both affine subspaces through the same apex-plus-rays normal form.
  rw [mem_affineHull_iff_exists_rayCombination]
  rw [AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, ?_⟩
    rw [hμ]
    simp [sub_eq_add_neg, add_comm, add_left_comm]
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, ?_⟩
    have hμ' :
        (∑ j : N, μ j • ray abar j) + basePoint bbar =
          (x - basePoint bbar) + basePoint bbar := by
      exact congrArg (fun t : Sum B N → ℝ ↦ t + basePoint bbar) hμ
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hμ'.symm

/-- The tableau apex itself is feasible. -/
theorem basePoint_mem_relaxation
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    basePoint bbar ∈ relaxation abar bbar := by
  -- The apex is the zero ray combination.
  refine (mem_relaxation_iff_exists_nonneg_rayCombination abar bbar
      (basePoint bbar)).2 ?_
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
  simp [basePoint]

/-- The affine hull of `P(B)` is defined by the tableau equations
`x_i = b̄_i - ∑ j ∈ N, ā_{ij} x_j` for `i ∈ B`. -/
theorem affineSpan_relaxation_eq_affineHull
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    affineSpan ℝ (relaxation abar bbar) = affineHull abar bbar := by
  classical
  apply le_antisymm
  · -- The affine span is contained in every affine subspace containing the tableau relaxation.
    exact affineSpan_le.2 (relaxation_subset_affineHull abar bbar)
  · intro x hx
    -- Every point of the affine hull is the apex plus a direction in the span of the tableau
    -- rays, and those rays already lie in the direction of the tableau affine span.
    rcases (mem_affineHull_iff_exists_rayCombination abar bbar x).1 hx with ⟨μ, rfl⟩
    have hbase :
        basePoint bbar ∈ affineSpan ℝ (relaxation abar bbar) :=
      subset_affineSpan ℝ _ (basePoint_mem_relaxation abar bbar)
    have hray :
        ∀ j : N,
          ray abar j ∈
            (affineSpan ℝ (relaxation abar bbar)).direction := by
      intro j
      have hshift_mem :
          basePoint bbar + ray abar j ∈ relaxation abar bbar := by
        refine (mem_relaxation_iff_exists_nonneg_rayCombination abar bbar
            (basePoint bbar + ray abar j)).2 ?_
        refine ⟨Pi.single j 1, ?_, ?_⟩
        · intro k
          by_cases hk : k = j
          · subst hk
            simp
          · simp [Pi.single, hk]
        · simp
      have hshift :
          basePoint bbar + ray abar j ∈
            affineSpan ℝ (relaxation abar bbar) :=
        subset_affineSpan ℝ _ hshift_mem
      have hdiff := AffineSubspace.vsub_mem_direction hshift hbase
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hdiff
    have hsum :
        ∑ j : N, μ j • ray abar j ∈
          (affineSpan ℝ (relaxation abar bbar)).direction := by
      refine Submodule.sum_mem _ ?_
      intro j hj
      exact Submodule.smul_mem _ _ (hray j)
    simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsum hbase

/-- The tableau relaxation `P(B)` has affine dimension `|N|`. -/
theorem finrank_direction_affineSpan_relaxation
    (abar : B → N → ℝ)
    (bbar : B → ℝ) :
    Module.finrank ℝ (affineSpan ℝ (relaxation abar bbar)).direction =
      Fintype.card N := by
  -- Rewrite the affine hull to the canonical translated span and compute the direction there.
  calc
    Module.finrank ℝ (affineSpan ℝ (relaxation abar bbar)).direction
        = Module.finrank ℝ (affineHull abar bbar).direction := by
            rw [affineSpan_relaxation_eq_affineHull]
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (ray abar))) := by
          rw [affineHull_eq_mk'_span_ray, AffineSubspace.direction_mk']
    _ = Fintype.card N := by
          simpa using finrank_span_eq_card (linearIndependent_ray abar)

end Geometry

end ReasLib.Tableau
