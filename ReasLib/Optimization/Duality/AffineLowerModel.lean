/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.SampledAffineMinorant
import ReasLib.LinearAlgebra.AffineMap
import ReasLib.Optimization.Duality.PrimalDualGap

/-!
# Sampled affine lower models for primal-dual gaps

Relative subgradients give affine minorants of primal slices. A convex
combination of these minorants lies below the slice at the corresponding
weighted average of the dual samples by concavity in the dual variable.

When the affine model attains its minimum on the primal set, the minimum
bounds the averaged dual slice infimum from below. A residual bound measured
against this minimum therefore bounds the primal-dual gap.
-/

open Finset
open scoped BigOperators

namespace ReasLib.Optimization.Duality

universe uX uU uι

variable {N : ℕ}
variable {X : Type uX} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {U : Type uU} [AddCommGroup U] [Module ℝ U]

variable {P : Set X} {S : Set U}
variable {f : X → ℝ}
variable {Ψ : X → U → ℝ}

section SampledAffineLowerModel

variable {ι : Type uι} [Fintype ι]
variable {α : ι → ℝ} {y g : ι → X} {u : ι → U}
variable {xN : X} {modelMin rN : ℝ}

omit [AddCommGroup U] [Module ℝ U] in
/-- The sampled affine model evaluates to the weighted sum of the sampled affine minorants. -/
private lemma sampled_model_apply (x : X) :
    (∑ k, α k • sampledAffineMinorant (y k) (g k) (Ψ (y k) (u k)) : X →ᵃ[ℝ] ℝ) x =
      ∑ k, α k * (Ψ (y k) (u k) + inner ℝ (g k) (x - y k)) := by
  simpa only [sampledAffineMinorant_apply] using
    (AffineMap.sum_smul_apply α (fun k ↦ sampledAffineMinorant (y k) (g k) (Ψ (y k) (u k))) x)

omit [AddCommGroup U] [Module ℝ U] in
/-- With nonnegative weights, the sum of the sampled affine minorants lies below the weighted
sum of the corresponding slices on `P`. -/
private lemma sampled_model_le_sampled_slice_sum
    (hα_nonneg : ∀ k, 0 ≤ α k)
    (h_subgrad : ∀ k : ι,
      g k ∈ subdifferentialWithin P (fun z ↦ Ψ z (u k)) (y k))
    {x : X} (hx : x ∈ P) :
    (∑ k, α k • sampledAffineMinorant (y k) (g k) (Ψ (y k) (u k)) : X →ᵃ[ℝ] ℝ) x ≤
      ∑ k, α k * Ψ x (u k) := by
  have hsupport :
      ∀ k : ι,
        Ψ (y k) (u k) + inner ℝ (g k) (x - y k) ≤ Ψ x (u k) := by
    intro k
    exact (mem_subdifferentialWithin_iff.mp (h_subgrad k)).2 hx
  -- Compare the weighted terms using their relative subgradient bounds.
  calc
    (∑ k, α k • sampledAffineMinorant (y k) (g k) (Ψ (y k) (u k)) : X →ᵃ[ℝ] ℝ) x =
        ∑ k, α k * (Ψ (y k) (u k) + inner ℝ (g k) (x - y k)) := by
      rw [sampled_model_apply]
    _ ≤ ∑ k, α k * Ψ x (u k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hsupport k) (hα_nonneg k)

omit [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] in
/-- For nonnegative weights summing to one, concavity bounds the weighted sum of the sampled
slice values by the slice value at the center of mass of the dual samples. -/
private lemma sampled_slice_sum_le_center_mass_slice
    (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_sum_one : ∑ k, α k = 1)
    (hu_mem : ∀ k, u k ∈ S)
    (h_concave_u : ∀ x ∈ P, ConcaveOn ℝ S (fun v ↦ Ψ x v))
    {x : X} (hx : x ∈ P) :
    ∑ k, α k * Ψ x (u k) ≤ Ψ x (Finset.univ.centerMass α u) := by
  have h_center_mass :
      Finset.univ.centerMass α (Ψ x ∘ u) ≤ Ψ x (Finset.univ.centerMass α u) := by
    -- Apply Jensen's inequality to the concave slice `v ↦ Ψ x v`.
    exact (h_concave_u x hx).le_map_centerMass
      (t := Finset.univ)
      (fun k _ ↦ hα_nonneg k)
      (by simp [hα_sum_one])
      (fun k _ ↦ hu_mem k)
  -- Rewrite the center of mass of real slice values as the normalized weighted sum.
  rw [Finset.centerMass_eq_of_sum_1 (t := Finset.univ)
      (w := α) (Ψ x ∘ u) hα_sum_one] at h_center_mass
  simpa [Function.comp] using h_center_mass

/-- For nonnegative weights summing to one, relative subgradients on `P` and concavity in the
dual variable on `S` ensure that the attained minimum `modelMin` of the weighted affine model
on `P` bounds the slice infimum at the center of mass of the dual samples from below. -/
public theorem model_min_le_slice_infimum
    (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_sum_one : ∑ k, α k = 1)
    (hu_mem : ∀ k, u k ∈ S)
    (h_subgrad : ∀ k : ι,
      g k ∈ subdifferentialWithin P (fun z ↦ Ψ z (u k)) (y k))
    (h_concave_u : ∀ x ∈ P, ConcaveOn ℝ S (fun v ↦ Ψ x v))
    (h_modelMin : IsLeast
      ((∑ k, α k • sampledAffineMinorant (y k) (g k) (Ψ (y k) (u k)) : X →ᵃ[ℝ] ℝ) '' P) modelMin) :
    modelMin ≤ sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α u)) '' P) := by
  rcases h_modelMin.1 with ⟨x0, hx0, _⟩
  refine le_csInf ?_ ?_
  · exact ⟨Ψ x0 (Finset.univ.centerMass α u), ⟨x0, hx0, rfl⟩⟩
  · rintro b ⟨x, hx, rfl⟩
    have h_lower_model := h_modelMin.2 (Set.mem_image_of_mem
      (⇑(∑ k, α k • sampledAffineMinorant (y k) (g k) (Ψ (y k) (u k)) : X →ᵃ[ℝ] ℝ)) hx)
    -- Chain the affine-model lower bound with Jensen's inequality at the averaged dual point.
    exact h_lower_model.trans <|
      (sampled_model_le_sampled_slice_sum hα_nonneg h_subgrad hx).trans <|
        sampled_slice_sum_le_center_mass_slice hα_nonneg hα_sum_one hu_mem h_concave_u hx

-- Relative subgradient inequalities bound each affine minorant by its sampled slice on `P`.
-- Jensen's inequality bounds the weighted sum of the slices by the slice at the dual center of
-- mass. The model minimum therefore bounds the infimum of that slice from below.
/-- If the convex combination of relative subgradient minorants has attained minimum `modelMin`
on `P` and the dual slices are concave on `S`, then `f xN - modelMin ≤ rN` bounds the
primal-dual gap formed with the slice infimum at the weighted dual average. -/
public theorem gap_le_residual_of_sampled_model
    (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_sum_one : ∑ k, α k = 1)
    (hu_mem : ∀ k, u k ∈ S)
    (h_subgrad : ∀ k : ι,
      g k ∈ subdifferentialWithin P (fun z ↦ Ψ z (u k)) (y k))
    (h_concave_u : ∀ x ∈ P, ConcaveOn ℝ S (fun v ↦ Ψ x v))
    (h_modelMin : IsLeast
      ((∑ k, α k • sampledAffineMinorant (y k) (g k) (Ψ (y k) (u k)) : X →ᵃ[ℝ] ℝ) '' P) modelMin)
    (h_residual : f xN - modelMin ≤ rN) :
    f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α u)) '' P) ≤ rN := by
  have h_modelMin_le_lowerValue :
      modelMin ≤ sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α u)) '' P) :=
    model_min_le_slice_infimum
      hα_nonneg hα_sum_one hu_mem h_subgrad h_concave_u h_modelMin
  -- Replace the canonical lower value by the smaller affine-model minimum, then use the residual
  -- estimate against that minimum.
  exact (sub_le_sub_left h_modelMin_le_lowerValue (f xN)).trans h_residual

end SampledAffineLowerModel

section SelectionMaps

variable {α : Fin (N + 1) → ℝ} {y : Fin (N + 1) → X}
variable {xN : X} {modelMin rN fStar φStar : ℝ}
variable {u : X → U} {g : X → X}

-- The sampled theorem specializes to the families `u ∘ y` and `g ∘ y`.
/-- With nonnegative weights summing to one, sample the dual selection `u` and the relative
subgradient selection `g` at `y k`. If the dual slices are concave on `S`, a residual bound
against the attained minimum of the resulting affine model also bounds the primal-dual gap
formed with the slice infimum at the center of mass of `u ∘ y`. -/
public theorem gap_le_residual_of_affine_model
    (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_sum_one : ∑ k, α k = 1)
    (hu_mem : ∀ k, u (y k) ∈ S)
    (h_subgrad :
      ∀ k : Fin (N + 1),
        g (y k) ∈ subdifferentialWithin P (fun z ↦ Ψ z (u (y k))) (y k))
    (h_concave_u : ∀ x ∈ P, ConcaveOn ℝ S (fun v ↦ Ψ x v))
    (h_modelMin : IsLeast
      ((∑ k, α k • sampledAffineMinorant (y k) (g (y k)) (Ψ (y k) (u (y k))) : X →ᵃ[ℝ] ℝ) '' P) modelMin)
    (h_residual : f xN - modelMin ≤ rN) :
    f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P) ≤ rN := by
  exact gap_le_residual_of_sampled_model
    (u := u ∘ y) (g := g ∘ y) hα_nonneg hα_sum_one hu_mem h_subgrad h_concave_u
    h_modelMin h_residual

-- The residual bounds the gap, and the two comparison bounds with weak duality give the interval.
/-- Under the relative subgradient, concavity, and attained affine-model hypotheses, suppose
`fStar` bounds the primal value from below, `φStar` bounds the averaged dual slice infimum from
above, and `φStar ≤ fStar`. The sum of the primal and dual deviations lies between zero and
the primal-dual gap, and that gap is at most the residual bound `rN`. -/
public theorem decomposition_bounds_of_affine_model
    (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_sum_one : ∑ k, α k = 1)
    (hu_mem : ∀ k, u (y k) ∈ S)
    (h_subgrad :
      ∀ k : Fin (N + 1),
        g (y k) ∈ subdifferentialWithin P (fun z ↦ Ψ z (u (y k))) (y k))
    (h_concave_u : ∀ x ∈ P, ConcaveOn ℝ S (fun v ↦ Ψ x v))
    (h_modelMin : IsLeast
      ((∑ k, α k • sampledAffineMinorant (y k) (g (y k)) (Ψ (y k) (u (y k))) : X →ᵃ[ℝ] ℝ) '' P) modelMin)
    (h_residual : f xN - modelMin ≤ rN)
    (h_primal : fStar ≤ f xN)
    (h_dual : sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P) ≤ φStar)
    (h_weak_duality : φStar ≤ fStar) :
    (f xN - fStar) + (φStar - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P)) ∈
        Set.Icc 0 (f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P)) ∧
      f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P) ≤ rN := by
  have h_gap :
      f xN - sInf ((fun x ↦ Ψ x (Finset.univ.centerMass α (u ∘ y))) '' P) ≤ rN :=
    gap_le_residual_of_affine_model
      hα_nonneg hα_sum_one hu_mem h_subgrad h_concave_u h_modelMin h_residual
  exact decomposition_mem_Icc_and_gap_le (f := f) (φ := fun v ↦ sInf ((fun x ↦ Ψ x v) '' P))
    h_primal h_dual h_weak_duality h_gap

end SelectionMaps

end ReasLib.Optimization.Duality
