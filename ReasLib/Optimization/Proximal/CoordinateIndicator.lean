/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.CoordinateProx
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.PolarCone.Subgradient
public import ReasLib.Analysis.AffineSpace.Hyperplane
import ReasLib.Analysis.Convex.Conjugate.Indicator
import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import ReasLib.Analysis.Convex.PolarCone.Coordinate
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Coordinate proximal operators of indicator functions

The proximal operator of the extended-real indicator of a nonempty closed convex
set returns a point of the set that minimizes Euclidean distance to the input.
For a closed convex cone, the Fenchel conjugate of its indicator is the
indicator of the polar cone. The Moreau decomposition then expresses the input
as a sum of orthogonal vectors in the cone and its polar. For a linear subspace,
this gives the decomposition into the subspace and its orthogonal complement.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 31.
-/

@[expose] public section

open scoped Topology Matrix

namespace ERealConvex

/-- A point of `C` minimizing the Euclidean distance to `z`. -/
def IsCoordinateClosestPoint {n : ℕ} (C : Set (Fin n → ℝ)) (z x : Fin n → ℝ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, Real.sqrt (dotProduct (z - x) (z - x)) ≤ Real.sqrt (dotProduct (z - y) (z - y))

/-- A decomposition of `z` into a vector in a cone `K` and a vector in its polar cone, with
complementary orthogonality. -/
def IsConePolarDecomposition {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ))
    (z x xStar : Fin n → ℝ) : Prop :=
  z = x + xStar ∧
    x ∈ (K : Set (Fin n → ℝ)) ∧
      xStar ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
        dotProduct x xStar = 0

/-- A decomposition of `z` into a vector in a subspace and a vector in its orthogonal
complement. -/
def IsOrthogonalSubspaceDecomposition {n : ℕ} (L : Submodule ℝ (Fin n → ℝ))
    (z x xStar : Fin n → ℝ) : Prop :=
  z = x + xStar ∧
    x ∈ (L : Set (Fin n → ℝ)) ∧
      xStar ∈ (orthogonalComplement n L : Set (Fin n → ℝ))

/-- For the indicator of a closed convex set `C`, the proximation operator is the closest point in
`C` to the target vector `z`. -/
theorem coordinateProx_indicator_isClosestPoint {n : ℕ}
    (C : Set (Fin n → ℝ))
    (hC_closed : ERealFunction.ClosedConvexFunction (extendedIndicator C))
    (hC_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (extendedIndicator C)) :
    ∀ z : Fin n → ℝ,
      IsCoordinateClosestPoint C z
        (coordinateProx (n := n) (extendedIndicator C) hC_closed hC_proper z) := by
  intro z
  let x := coordinateProx (n := n) (extendedIndicator C) hC_closed hC_proper z
  have hgraph :
      IsCoordinateSubgradientDecomposition (extendedIndicator C) z x (z - x) := by
    simpa [x] using
      (coordinateProx_decomposition (n := n) (extendedIndicator C)
        hC_closed hC_proper z).2.2.2.1
  have hsub :
      SatisfiesSubgradientInequality (extendedIndicator C) x (dotProductEquiv ℝ (Fin n) (z - x)) :=
    hgraph.2
  rcases hC_proper.2.1 with ⟨⟨c, μ⟩, hc⟩
  have hcC : c ∈ C := by
    by_contra hcnot
    have htop : (⊤ : EReal) ≤ (μ : EReal) := by
      simpa only [extendedIndicator_of_not_mem hcnot] using hc.2
    exact EReal.coe_ne_top μ (top_le_iff.mp htop)
  have hxC : x ∈ C := by
    by_contra hxnot
    have hcineq := hsub c
    have hcval : extendedIndicator C c = 0 := extendedIndicator_of_mem hcC
    have hxval : extendedIndicator C x = ⊤ := extendedIndicator_of_not_mem hxnot
    rw [hcval, hxval] at hcineq
    rw [EReal.top_add_coe] at hcineq
    simp at hcineq
  refine ⟨hxC, ?_⟩
  intro y hy
  have hineq := hsub y
  have hyval : extendedIndicator C y = 0 := extendedIndicator_of_mem hy
  have hxval : extendedIndicator C x = 0 := extendedIndicator_of_mem hxC
  rw [hyval, hxval] at hineq
  simp only [zero_add] at hineq
  change ((dotProduct (z - x) (y - x) : ℝ) : EReal) ≤ 0 at hineq
  have hdot : dotProduct (z - x) (y - x) ≤ 0 := by
    exact_mod_cast hineq
  have hcross : 0 ≤ dotProduct (z - x) (x - y) := by
    rw [← neg_sub y x, dotProduct_neg]
    exact neg_nonneg.mpr hdot
  have hsum : z - y = (z - x) + (x - y) := by abel
  have hsq : dotProduct (z - x) (z - x) ≤ dotProduct (z - y) (z - y) := by
    rw [hsum]
    simp only [dotProduct_add, add_dotProduct]
    rw [dotProduct_comm (x - y) (z - x)]
    nlinarith [dotProduct_self_nonneg (x - y)]
  exact Real.sqrt_le_sqrt hsq

/-- For the indicator of a closed convex cone `K`, the Moreau decomposition becomes the cone-polar
decomposition, and the Fenchel conjugate is the indicator of the polar cone `Kᵒ`. -/
theorem coordinateProx_conePolarDecomposition {n : ℕ}
    (K : ConvexCone ℝ (Fin n → ℝ))
    (hK_closed : ERealFunction.ClosedConvexFunction (extendedIndicator (K : Set (Fin n → ℝ))))
    (hK_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (extendedIndicator (K : Set (Fin n → ℝ)))) :
    ∀ z : Fin n → ℝ,
      let x := coordinateProx (n := n) (extendedIndicator (K : Set (Fin n → ℝ)))
        hK_closed hK_proper z
      let xStar := conjugateCoordinateProx (n := n)
        (extendedIndicator (K : Set (Fin n → ℝ))) hK_closed hK_proper z
      fenchelConjugate (extendedIndicator (K : Set (Fin n → ℝ))) =
          extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ))) ∧
        IsConePolarDecomposition K z x xStar := by
  intro z
  let f := extendedIndicator (K : Set (Fin n → ℝ))
  let x := coordinateProx (n := n) f hK_closed hK_proper z
  let y := conjugateCoordinateProx (n := n) f hK_closed hK_proper z
  change fenchelConjugate f =
      extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ))) ∧
    IsConePolarDecomposition K z x y
  obtain ⟨⟨k, μ⟩, hk⟩ := hK_proper.2.1
  have hKne : (K : Set (Fin n → ℝ)).Nonempty := by
    refine ⟨k, ?_⟩
    by_contra hnot
    have htop : (⊤ : EReal) ≤ (μ : EReal) := by
      simpa only [extendedIndicator_of_not_mem hnot] using hk.2
    exact EReal.coe_ne_top μ (top_le_iff.mp htop)
  have hpolar :
      (PointedCone.dual (-dotProductBilin ℝ ℝ) (K : Set (Fin n → ℝ)) : Set _) =
        euclideanPolarCone (K : Set (Fin n → ℝ)) := by
    ext p
    exact PointedCone.mem_negDotProduct_dual_iff
  have hconj : fenchelConjugate f =
      extendedIndicator (euclideanPolarCone (K : Set (Fin n → ℝ))) := by
    rw [fenchelConjugate_extendedIndicator_eq_coordinate,
      SupportFunction.coordinate_convexCone_eq_polarIndicator K hKne, hpolar]
  have hyEq : y = z - x := by
    simpa [f, x, y] using
      (conjugateCoordinateProx_eq_sub
        (n := n) f hK_closed hK_proper z)
  have hgraph : IsCoordinateSubgradientDecomposition f z x (z - x) := by
    simpa [f, x] using
      (coordinateProx_decomposition (n := n) f hK_closed hK_proper z).2.2.2.1
  have hgeom :
      x ∈ (K : Set (Fin n → ℝ)) ∧
        z - x ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧
          dotProduct x (z - x) = 0 :=
    (helperForCorollary_23_5_4_indicatorSubgradient_iff_mem_polar_orthogonal
      K hKne x (z - x)).mp hgraph.2
  refine ⟨hconj, ?_⟩
  change z = x + y ∧ x ∈ (K : Set (Fin n → ℝ)) ∧
    y ∈ euclideanPolarCone (K : Set (Fin n → ℝ)) ∧ dotProduct x y = 0
  rw [hyEq]
  exact ⟨hgraph.1, hgeom⟩

/-- For the indicator of a subspace `L`, the Moreau decomposition is the orthogonal decomposition
with respect to `L`. -/
theorem coordinateProx_subspaceDecomposition {n : ℕ}
    (L : Submodule ℝ (Fin n → ℝ))
    (hL_closed : ERealFunction.ClosedConvexFunction (extendedIndicator (L : Set (Fin n → ℝ))))
    (hL_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (extendedIndicator (L : Set (Fin n → ℝ)))) :
    ∀ z : Fin n → ℝ,
      let x := coordinateProx (n := n) (extendedIndicator (L : Set (Fin n → ℝ)))
        hL_closed hL_proper z
      let xStar := conjugateCoordinateProx (n := n)
        (extendedIndicator (L : Set (Fin n → ℝ))) hL_closed hL_proper z
      IsOrthogonalSubspaceDecomposition L z x xStar := by
  intro z
  let f := extendedIndicator (L : Set (Fin n → ℝ))
  let x := coordinateProx (n := n) f hL_closed hL_proper z
  let y := conjugateCoordinateProx (n := n) f hL_closed hL_proper z
  change IsOrthogonalSubspaceDecomposition L z x y
  have hyEq : y = z - x := by
    simpa [f, x, y] using
      (conjugateCoordinateProx_eq_sub
        (n := n) f hL_closed hL_proper z)
  have hgraph : IsCoordinateSubgradientDecomposition f z x (z - x) := by
    simpa [f, x] using
      (coordinateProx_decomposition (n := n) f hL_closed hL_proper z).2.2.2.1
  rcases hgraph with ⟨hzsum, hsub⟩
  have hIsSub : SatisfiesSubgradientInequality f x (dotProductEquiv ℝ (Fin n) (z - x)) := hsub
  have hxL : x ∈ (L : Set (Fin n → ℝ)) := by
    by_contra hnot
    have h0 := hIsSub 0
    rw [show f x = ⊤ from extendedIndicator_of_not_mem hnot,
      show f 0 = 0 from extendedIndicator_of_mem L.zero_mem, EReal.top_add_coe] at h0
    exact (by simp : ¬ (⊤ : EReal) ≤ 0) h0
  refine ⟨?_, hxL, ?_⟩
  · rwa [hyEq]
  · rw [hyEq]
    intro l hl
    have pairing_le (q : Fin n → ℝ) (hq : q ∈ L) : dotProduct (z - x) q ≤ 0 := by
      have h := hIsSub (x + q)
      rw [show f x = 0 from extendedIndicator_of_mem hxL,
        show f (x + q) = 0 from extendedIndicator_of_mem (L.add_mem hxL hq),
        zero_add, add_sub_cancel_left, dotProductEquiv_apply_apply] at h
      exact_mod_cast h
    have hminus := pairing_le (-l) (L.neg_mem hl)
    rw [dotProduct_neg] at hminus
    exact le_antisymm (pairing_le l hl) (neg_nonpos.mp hminus)

end ERealConvex
