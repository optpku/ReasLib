/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceDerivative
public import ReasLib.Analysis.Convex.ERealHalfspace
import ReasLib.Data.EReal.FiniteSum

/-!
# Subdifferentials of saddle kernels

The subdifferential of an extended-real saddle kernel at a point is the product
of the supergradient set in the first variable and the subgradient set in the
second variable. The second-slice supporting inequality agrees with the usual
subgradient inequality under the dot-product identification of vectors and
linear functionals.

Both supporting sets are intersections of closed convex affine halfspaces.
Their product is therefore closed and convex at every point, including when
one of the supporting sets is empty.
-/

@[expose] public section

open scoped Pointwise

namespace Bifunction

/-- Vectors giving a global affine lower bound for the second slice at the base point. -/
def secondSubgradients {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {vStar | ∀ v' : Fin n → ℝ, K u v' ≥ K u v + ((∑ j : Fin n, vStar j * (v' j - v j)) : EReal)}

/-- The second supporting inequality is the subgradient inequality for the second slice under
the dot-product identification of coordinate vectors with linear functionals. -/
theorem mem_secondSubgradients_iff {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} {u : Fin m → ℝ} {v vStar : Fin n → ℝ} :
    vStar ∈ secondSubgradients K u v ↔
      dotProductEquiv ℝ (Fin n) vStar ∈ subgradientInequalitySet (K u) v := by
  rw [mem_subgradientInequalitySet]
  change (∀ w, K u w ≥ K u v + ((∑ j : Fin n, vStar j * (w j - v j)) : EReal)) ↔ _
  have hsum (w : Fin n → ℝ) : ((∑ j, vStar j * (w j - v j) : ℝ) : EReal) =
      ∑ j, (vStar j : EReal) * ((w j : EReal) - v j) := by
    simpa only [EReal.coe_mul, EReal.coe_sub] using
      (ereal_sum_coe Finset.univ (fun j => vStar j * (w j - v j))).symm
  simp [SatisfiesSubgradientInequality, dotProductEquiv_apply_apply, dotProduct,
    Pi.sub_apply, hsum]

/-- The subdifferential at `(u, v)` is the product of the first-slice supergradients
and the second-slice subgradients of `K`. -/
def productSubdifferentialAt {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  firstSupergradients K u v ×ˢ secondSubgradients K u v

/-- A pair belongs to the product subdifferential exactly when its components are a
first-slice supergradient and a second-slice subgradient. -/
theorem mem_productSubdifferentialAt {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} {u : Fin m → ℝ} {v : Fin n → ℝ}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ productSubdifferentialAt K u v ↔
      p.1 ∈ firstSupergradients K u v ∧ p.2 ∈ secondSubgradients K u v :=
  Iff.rfl

/-- An extended-real saddle kernel whose negated first slices and second slices
have convex real-height epigraphs on their whole coordinate spaces. -/
structure SaddleKernel (m n : ℕ) where
  toFun : (Fin m → ℝ) → (Fin n → ℝ) → EReal
  isSaddle : (∀ v : Fin n → ℝ, ConvexFunction (fun u : Fin m → ℝ => -toFun u v)) ∧
    ∀ u : Fin m → ℝ, ConvexFunction (fun v : Fin n → ℝ => toFun u v)

/-- The set-valued subdifferential sends a point to the product of the two
supporting sets of the saddle kernel there. -/
def SaddleKernel.subdifferential {m n : ℕ} (K : SaddleKernel m n)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  productSubdifferentialAt K.toFun p.1 p.2

/-- The first-slice supergradient set is an intersection
of closed convex affine halfspaces, hence is itself closed and convex. -/
lemma firstSupergradients_isClosed_convex
    {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    IsClosed (firstSupergradients K u v) ∧
      Convex ℝ (firstSupergradients K u v) := by
  have hEq : firstSupergradients K u v =
      ⋂ u' : Fin m → ℝ,
        {uStar : Fin m → ℝ |
          K u' v ≤ K u v + ((∑ i : Fin m, uStar i * (u' i - u i)) : EReal)} := by
    -- Unfold the definition so the universal quantifier becomes an indexed intersection.
    ext uStar
    simp [firstSupergradients]
  rw [hEq]
  constructor
  · -- Each slice is a closed affine halfspace, and intersections preserve closedness.
    exact isClosed_iInter fun u' : Fin m → ℝ =>
      (EReal.isClosed_convex_le_add_coe_dotProduct
        (α := K u' v) (c := K u v) (a := fun i => u' i - u i)).1
  · -- The same intersection description preserves convexity.
    exact convex_iInter fun u' : Fin m → ℝ =>
      (EReal.isClosed_convex_le_add_coe_dotProduct
        (α := K u' v) (c := K u v) (a := fun i => u' i - u i)).2

/-- The second-slice subgradient set is an intersection
of closed convex affine halfspaces, hence is itself closed and convex. -/
lemma secondSubgradients_isClosed_convex
    {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    IsClosed (secondSubgradients K u v) ∧
      Convex ℝ (secondSubgradients K u v) := by
  have hEq : secondSubgradients K u v =
      ⋂ v' : Fin n → ℝ,
        {vStar : Fin n → ℝ |
          K u v' ≥ K u v + ((∑ i : Fin n, vStar i * (v' i - v i)) : EReal)} := by
    -- Unfold the definition so the universal quantifier becomes an indexed intersection.
    ext vStar
    simp [secondSubgradients]
  rw [hEq]
  constructor
  · -- Each slice is a closed affine halfspace, and intersections preserve closedness.
    exact isClosed_iInter fun v' : Fin n → ℝ =>
      (EReal.isClosed_convex_add_coe_dotProduct_le
        (α := K u v') (c := K u v) (a := fun i => v' i - v i)).1
  · -- The same intersection description preserves convexity.
    exact convex_iInter fun v' : Fin n → ℝ =>
      (EReal.isClosed_convex_add_coe_dotProduct_le
        (α := K u v') (c := K u v) (a := fun i => v' i - v i)).2

/-- Every product subdifferential fiber of an extended-real bifunction is closed and
convex, including when either supporting set is empty. -/
theorem productSubdifferentialAt_isClosed_convex {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    IsClosed (productSubdifferentialAt K u v) ∧
      Convex ℝ (productSubdifferentialAt K u v) := by
  have hFirst := firstSupergradients_isClosed_convex K u v
  have hSecond := secondSubgradients_isClosed_convex K u v
  exact ⟨hFirst.1.prod hSecond.1, hFirst.2.prod hSecond.2⟩

/-- At every point, the subdifferential of a saddle kernel is a possibly empty
closed convex subset of the product coordinate space. -/
theorem SaddleKernel.subdifferential_isClosed_convex {m n : ℕ}
    (K : SaddleKernel m n) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    IsClosed (K.subdifferential (u, v)) ∧ Convex ℝ (K.subdifferential (u, v)) :=
  productSubdifferentialAt_isClosed_convex K.toFun u v

/-- At a finite base point, negating a first-slice supergradient gives a subgradient of
the negated slice. -/
lemma mem_negFirstSliceSubgradient_iff
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (uStar : Fin m → ℝ) :
    SatisfiesSubgradientInequality (fun x : Fin m → ℝ => -K x v) u (dotProductEquiv ℝ (Fin m) (-uStar)) ↔
      uStar ∈ firstSupergradients K u v := by
  constructor
  · intro hSub
    intro z
    let S : EReal := (((∑ i : Fin m, uStar i * (z i - u i) : ℝ)) : EReal)
    -- Rewrite the subgradient inequality on the negated slice into the original saddle inequality.
    have hPair :
        (((dotProductEquiv ℝ (Fin m) (-uStar)) (z - u) : ℝ) : EReal) = -S := by
      simp [S, dotProductEquiv_apply_apply, dotProduct, sub_eq_add_neg]
    have hSlice :
        -K u v + (((dotProductEquiv ℝ (Fin m) (-uStar)) (z - u) : ℝ) : EReal) ≤ -K z v := by
      simpa using hSub z
    have hSTop : S ≠ (⊤ : EReal) := by simp [S]
    have hSBot : S ≠ (⊥ : EReal) := by simp [S]
    have hRewrite :
        -(K u v + S) = -K u v + (((dotProductEquiv ℝ (Fin m) (-uStar)) (z - u) : ℝ) : EReal) := by
      rw [hPair]
      rw [EReal.neg_add (Or.inl hFinite.2) (Or.inr hSBot)]
      simp [sub_eq_add_neg]
    have hNeg :
        -(K u v + S) ≤ -K z v := by
      simpa [hRewrite] using hSlice
    have hOrig : K z v ≤ K u v + S := (EReal.neg_le_neg_iff).mp hNeg
    simpa [S, ← ereal_sum_coe] using hOrig
  · intro hMem
    intro z
    let S : EReal := (((∑ i : Fin m, uStar i * (z i - u i) : ℝ)) : EReal)
    -- The saddle inequality is equivalent to the subgradient inequality after negation.
    have hOrig : K z v ≤ K u v + S := by
      simpa [S, ← ereal_sum_coe] using hMem z
    have hNeg : -(K u v + S) ≤ -K z v := (EReal.neg_le_neg_iff).mpr hOrig
    have hPair :
        (((dotProductEquiv ℝ (Fin m) (-uStar)) (z - u) : ℝ) : EReal) = -S := by
      simp [S, dotProductEquiv_apply_apply, dotProduct, sub_eq_add_neg]
    have hSTop : S ≠ (⊤ : EReal) := by simp [S]
    have hSBot : S ≠ (⊥ : EReal) := by simp [S]
    have hRewrite :
        -(K u v + S) = -K u v + (((dotProductEquiv ℝ (Fin m) (-uStar)) (z - u) : ℝ) : EReal) := by
      rw [hPair]
      rw [EReal.neg_add (Or.inl hFinite.2) (Or.inr hSBot)]
      simp [sub_eq_add_neg]
    simpa [hRewrite] using hNeg

end Bifunction
