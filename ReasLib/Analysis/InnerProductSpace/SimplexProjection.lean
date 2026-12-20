/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Defs
public import ReasLib.Analysis.InnerProductSpace.HyperplaneProjection
public import ReasLib.Analysis.InnerProductSpace.OrthantProjection
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Euclidean projection onto the standard simplex

Subtract a common scalar from all coordinates and take the coordinatewise
positive part. If the resulting coordinates sum to one, they give the unique
nearest point on the standard simplex. The proof writes the simplex as the
intersection of the nonnegative orthant and the sum-one hyperplane.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

@[expose] public section

noncomputable section

open WithLp (ofLp toLp)
open scoped RealInnerProductSpace

section

variable {ι : Type*} [Fintype ι]

-- Local declaration justification (source-local notation): proof-local coordinate type keeps transported formulas readable.
local notation "X" => ι → ℝ
-- Local declaration justification (source-local notation): proof-local Euclidean ambient type keeps theorem statements readable.
local notation "E" => EuclideanSpace ℝ ι
-- Local declaration justification (source-local notation): source mathematical set expression is repeated in the proof.
local notation "Δ" => (toLp 2 '' (standardSimplex ℝ ι : Set X) : Set E)
-- Local declaration justification (source-local notation): source mathematical set expression is repeated in the proof.
local notation "K" => (toLp 2 '' (Set.Ici (0 : X) : Set X) : Set E)
-- Local declaration justification (source-local notation): distinguished all-ones vector is repeated in the proof.
local notation "e" => (toLp 2 (1 : X) : E)

private lemma mem_hyperplane_ones_iff_sum_eq_one (x : X) :
    toLp 2 x ∈ (hyperplane e 1 : Set E) ↔ ∑ i, x i = 1 := by
  change toLp 2 x ∈ hyperplane (toLp 2 (1 : X)) 1 ↔ _
  rw [mem_hyperplane_iff]
  rw [show inner ℝ (toLp 2 (1 : X)) (toLp 2 x) = x ⬝ᵥ (1 : X) by
    simpa using (EuclideanSpace.inner_toLp_toLp (1 : X) x)]
  simp [dotProduct_one]

private lemma stdSimplex_image_eq_hyperplane_inter_nonnegativeOrthant :
    Δ = (hyperplane e 1 : Set E) ∩ K := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [standardSimplex, Set.mem_ofPred_eq] at hx
    exact ⟨(mem_hyperplane_ones_iff_sum_eq_one x).2 hx.2, ⟨x, hx.1, rfl⟩⟩
  · rintro ⟨hyH, hyK⟩
    rcases hyK with ⟨x, hx_nonneg, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [standardSimplex, Set.mem_ofPred_eq]
    exact ⟨hx_nonneg, (mem_hyperplane_ones_iff_sum_eq_one x).1 hyH⟩

/-- On a finite Euclidean product, projection onto the transported standard simplex is the
singleton of the transported positive part after a scalar shift whose coordinates sum to one. -/
theorem projection_mapping_stdSimplex_eq_singleton_posPart_sub_smul_one
    (x : E) (μ : ℝ) (hμ : ∑ i, ((x.ofLp - μ • (1 : X))⁺) i = 1) :
    P[Δ] x = {toLp 2 ((x.ofLp - μ • (1 : X))⁺)} := by
  have horthant :
      P[K] (x - μ • e) = {toLp 2 ((x.ofLp - μ • (1 : X))⁺)} := by
    simpa using projection_mapping_nonnegativeOrthantImage_eq_singleton_posPart (x - μ • e)
  have hsubset : P[K] (x - μ • e) ⊆ (hyperplane e 1 : Set E) := by
    intro y hy
    rw [horthant] at hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact (mem_hyperplane_ones_iff_sum_eq_one _).2 hμ
  calc
    P[Δ] x = P[((hyperplane e 1 : Set E) ∩ K)] x := by
      rw [stdSimplex_image_eq_hyperplane_inter_nonnegativeOrthant]
    _ = P[K] (x - μ • e) := by
      refine projection_mapping_hyperplane_inter_eq_shifted_projection_mapping e 1 K x μ ?_ hsubset
      rw [horthant]
      exact Set.singleton_nonempty _
    _ = {toLp 2 ((x.ofLp - μ • (1 : X))⁺)} := horthant

end
