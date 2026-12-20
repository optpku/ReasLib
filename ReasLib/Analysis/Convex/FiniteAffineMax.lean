/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

public import ReasLib.Analysis.Convex.StdSimplexMax

/-!
# Finite maxima of affine functions

The pointwise maximum of a nonempty finite family of real affine functions is
convex on any convex domain, and at every point some branch attains the maximum.

For the maximum of absolute matrix-row pairings minus row offsets, the two signs
of each row give two affine branches with the same offset. The resulting finite
maximum equals the supremum of the weighted branch scores over the standard
simplex on the signed row indices.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 6.
-/

public section

universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type v}
variable {domain : Set E} {z : E → ℝ} {branches : Finset ι}
variable {affineBranch : ι → E →ᵃ[ℝ] ℝ}

private theorem convexOn_affine_branch (hdomain : Convex ℝ domain) (i : ι) : ConvexOn ℝ domain (affineBranch i) := by
  have hid : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x) := convexOn_id convex_univ
  have h := (hid.comp_affineMap (affineBranch i)).subset (by simp) hdomain
  exact h.congr (fun x hx ↦ rfl)

private theorem convexOn_finset_sup_affine_aux (hdomain : Convex ℝ domain) (hbranches : branches.Nonempty) :
    ConvexOn ℝ domain (fun x ↦ branches.sup' hbranches (fun i ↦ affineBranch i x)) := by
  classical
  induction hbranches using Finset.Nonempty.cons_induction with
  | singleton i => simpa using convexOn_affine_branch hdomain i
  | cons i s his hs ih =>
      have hsup : ConvexOn ℝ domain (fun x ↦ max (affineBranch i x) (s.sup' hs (fun j ↦ affineBranch j x))) := by
        apply (convexOn_affine_branch hdomain i).sup ih |>.congr
        intro x hx
        rfl
      refine hsup.congr fun x hx ↦ ?_
      have hcons : (Finset.cons i s his).sup' (Finset.cons_nonempty his) (fun j ↦ affineBranch j x) = max (affineBranch i x) (s.sup' hs (fun j ↦ affineBranch j x)) := by
        simpa using (show (Finset.cons i s his).sup' (Finset.cons_nonempty his) (fun j ↦ affineBranch j x) = (fun j ↦ affineBranch j x) i ⊔ s.sup' hs (fun j ↦ affineBranch j x) from Finset.sup'_cons hs (fun j ↦ affineBranch j x))
      exact hcons.symm

/-- An active branch of a finite affine supremum exists at every point of its domain. -/
theorem exists_mem_eq_finset_sup_affine (hbranches : branches.Nonempty)
    (hmax : ∀ x ∈ domain, z x = branches.sup' hbranches (fun i ↦ affineBranch i x))
    {x : E} (hx : x ∈ domain) :
    ∃ i ∈ branches, z x = affineBranch i x ∧ ∀ j ∈ branches, affineBranch j x ≤ affineBranch i x := by
  obtain ⟨i, hi, hsup⟩ := branches.exists_mem_eq_sup' hbranches (fun j ↦ affineBranch j x)
  refine ⟨i, hi, ?_, ?_⟩
  · calc z x = branches.sup' hbranches (fun j ↦ affineBranch j x) := hmax x hx
         _ = affineBranch i x := hsup
  · intro j hj
    rw [← hsup]
    exact Finset.le_sup' (fun k ↦ affineBranch k x) hj

/-- Every point of the domain has an affine branch attaining the finite supremum. -/
theorem exists_mem_eq_finset_sup_affine_on (hbranches : branches.Nonempty)
    (hmax : ∀ x ∈ domain, z x = branches.sup' hbranches (fun i ↦ affineBranch i x)) :
    ∀ x ∈ domain, ∃ i ∈ branches, z x = affineBranch i x ∧ ∀ j ∈ branches, affineBranch j x ≤ affineBranch i x := by
  intro x hx
  exact exists_mem_eq_finset_sup_affine hbranches hmax hx

/-- A finite supremum of affine real-valued maps is convex on a convex domain. -/
theorem convexOn_of_eq_finset_sup_affine (hbranches : branches.Nonempty)
    (hmax : ∀ x ∈ domain, z x = branches.sup' hbranches (fun i ↦ affineBranch i x))
    (hdomain : Convex ℝ domain) : ConvexOn ℝ domain z :=
  (convexOn_finset_sup_affine_aux hdomain hbranches).congr fun x hx ↦ (hmax x hx).symm

section InnerProduct

open scoped RealInnerProductSpace

/-- The maximum of a nonempty finite family of affine functions given by inner products
and constant offsets is convex on the whole space. -/
theorem convexOn_finset_sup_inner_add_const {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type v} [Fintype ι] [Nonempty ι]
    (a : ι → E) (b : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun s ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ⟪s, a i⟫ + b i)) := by
  let branch (i : ι) : E →ᵃ[ℝ] ℝ :=
    (innerSL ℝ (a i)).toLinearMap.toAffineMap + AffineMap.const ℝ E (b i)
  refine convexOn_of_eq_finset_sup_affine (affineBranch := branch)
    Finset.univ_nonempty ?_ convex_univ
  intro s _
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  funext i
  change ⟪s, a i⟫ + b i = innerSL ℝ (a i) s + b i
  rw [innerSL_apply_apply, real_inner_comm s (a i)]

end InnerProduct

namespace ReasLib.Analysis.Convex

open scoped BigOperators

variable {m : ℕ+} {n : ℕ}

/-- The signed affine score of a row evaluates the positive or negative row pairing
and subtracts the same offset on both branches. -/
@[expose] noncomputable def signedRowScore
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) (x : EuclideanSpace ℝ (Fin n)) : (Fin (m : ℕ) ⊕ Fin (m : ℕ)) → ℝ :=
  Sum.elim
    (fun j ↦ dotProduct (A j) x - b j)
    (fun j ↦ -dotProduct (A j) x - b j)

/-- The maximum of the absolute row pairings minus their offsets equals the finite maximum
of the positive and negative signed row scores. -/
lemma sup'_abs_row_eq_sup'_signedRowScore
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) (x : EuclideanSpace ℝ (Fin n)) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m : ℕ) ↦ |dotProduct (A j) x| - b j) =
      Finset.univ.sup' Finset.univ_nonempty (signedRowScore A b x) := by
  -- Each absolute-value term is the maximum of its positive and negative signed branches.
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro j hj
    rw [abs_eq_max_neg, ← max_sub_sub_right]
    have h_inl :
        dotProduct (A j) x - b j ≤
          Finset.univ.sup' Finset.univ_nonempty (signedRowScore A b x) := by
      exact
        Finset.le_sup'_of_le
          (f := signedRowScore A b x)
          (s := Finset.univ)
          (b := Sum.inl j)
          (by simp)
          (by simp [signedRowScore])
    have h_inr :
        -dotProduct (A j) x - b j ≤
          Finset.univ.sup' Finset.univ_nonempty (signedRowScore A b x) := by
      exact
        Finset.le_sup'_of_le
          (f := signedRowScore A b x)
          (s := Finset.univ)
          (b := Sum.inr j)
          (by simp)
          (by simp [signedRowScore])
    exact
      max_le_iff.mpr ⟨h_inl, h_inr⟩
  · rw [Finset.sup'_le_iff]
    intro k hk
    cases k with
    | inl j =>
        -- The positive branch is dominated by the absolute-value term for the same row.
        exact
          (sub_le_sub_right (le_abs_self (dotProduct (A j) x)) (b j)).trans <|
            (by
              exact
                Finset.le_sup'
                  (fun i : Fin (m : ℕ) ↦ |dotProduct (A i) x| - b i)
                  (Finset.mem_univ j))
    | inr j =>
        -- The negative branch is dominated by the same absolute-value term.
        exact
          (sub_le_sub_right (neg_le_abs (dotProduct (A j) x)) (b j)).trans <|
            (by
              exact
                Finset.le_sup'
                  (fun i : Fin (m : ℕ) ↦ |dotProduct (A i) x| - b i)
                  (Finset.mem_univ j))

/-- The simplex-weighted signed row score is the dot product with the stacked matrix
`Matrix.fromRows A (-A)` applied to the evaluation point, minus the dot product with
the duplicated offset `Sum.elim b b`. -/
lemma signedRowScore_weighted_sum_eq_dotProduct_sub
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) (x : EuclideanSpace ℝ (Fin n))
    (u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ))) :
    ∑ k, u.weights k * signedRowScore A b x k =
      dotProduct ((Matrix.fromRows A (-A)).mulVec x) u.weights -
        dotProduct (Sum.elim b b) u.weights := by
  have hscore :
      signedRowScore A b x =
        ((Matrix.fromRows A (-A)).mulVec x) - Sum.elim b b := by
    -- Expanding the stacked matrix action identifies each signed branch pointwise.
    funext k
    cases k with
    | inl j =>
        simp [signedRowScore, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct]
    | inr j =>
        simp [signedRowScore, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct]
  -- Commute the dot product once, then use the pointwise score identity.
  calc
    ∑ k, u.weights k * signedRowScore A b x k =
        dotProduct u.weights (signedRowScore A b x) := by
          simp [dotProduct]
    _ = dotProduct (signedRowScore A b x) u.weights := by
          rw [dotProduct_comm]
    _ = dotProduct (((Matrix.fromRows A (-A)).mulVec x) - Sum.elim b b) u.weights := by
          rw [hscore]
    _ = dotProduct ((Matrix.fromRows A (-A)).mulVec x) u.weights -
          dotProduct (Sum.elim b b) u.weights := by
          rw [sub_dotProduct]

/-- Stacking `A` and `-A` and duplicating `b` identifies the maximum of the absolute row
pairings minus their offsets with the supremum of the resulting affine functional over
the standard simplex on the signed row index set. -/
theorem sup'_abs_row_eq_sSup_signed_simplex
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) (x : EuclideanSpace ℝ (Fin n)) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m : ℕ) ↦ |dotProduct (A j) x| - b j) =
      sSup (Set.range fun u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ)) ↦
        dotProduct ((Matrix.fromRows A (-A)).mulVec x) u.weights -
          dotProduct (Sum.elim b b) u.weights) := by
  have hrange :
      Set.range (fun u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ)) ↦ ∑ k, u.weights k * signedRowScore A b x k) =
        Set.range fun u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ)) ↦
          dotProduct ((Matrix.fromRows A (-A)).mulVec x) u.weights -
            dotProduct (Sum.elim b b) u.weights := by
    -- The adapter lemma identifies the two parameterized value sets pointwise.
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, (signedRowScore_weighted_sum_eq_dotProduct_sub A b x u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, signedRowScore_weighted_sum_eq_dotProduct_sub A b x u⟩
  -- Rewrite the rowwise absolute maximum as a signed maximum, then pass to simplex averages.
  calc
    Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m : ℕ) ↦ |dotProduct (A j) x| - b j) =
      Finset.univ.sup' Finset.univ_nonempty (signedRowScore A b x) := by
        simpa using sup'_abs_row_eq_sup'_signedRowScore A b x
    _ = sSup (Set.range fun u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ)) ↦
          ∑ k, u.weights k * signedRowScore A b x k) := by
        simpa using
          sup'_eq_sSup_stdSimplex_weighted_sum (f := signedRowScore A b x)
    _ = sSup (Set.range fun u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ)) ↦
          dotProduct ((Matrix.fromRows A (-A)).mulVec x) u.weights -
            dotProduct (Sum.elim b b) u.weights) := by
        rw [hrange]

end ReasLib.Analysis.Convex
