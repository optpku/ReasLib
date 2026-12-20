/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure.MixedSum
public import ReasLib.Analysis.Convex.Polyhedral.Epigraph

/-!
# Closure of sums with polyhedral summands

The closure of a finite sum of proper convex functions equals the sum of
their closures when there is a point in the effective domains of the
selected polyhedral summands and in the relative interiors of the
effective domains of all remaining summands. Polyhedrality is expressed
on the Euclidean epigraph and supplies the closedness needed for the
selected summands.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 20.
-/

public section

open scoped BigOperators

/-- Closure commutes with a sum of proper convex functions when the domains of the
polyhedral summands meet the relative interiors of all remaining domains. -/
lemma sum_closure_eq_closure_sum_of_polyhedral_epigraphs
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal) (Ipoly : Set (Fin m))
    (hpoly : ∀ i : Fin m, i ∈ Ipoly → IsPolyhedralConvexSet (n + 1)
      (prodLinearEquiv_append_coord n '' epigraph Set.univ (f i)))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      Set.Nonempty
        ((⋂ i : {i : Fin m // i ∈ Ipoly},
            ((fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
          ∩
          (⋂ i : {i : Fin m // i ∉ Ipoly},
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))))) :
    (fun x ↦ ∑ i, convexFunctionClosure (f i) x) =
      convexFunctionClosure (fun x ↦ ∑ i, f i x) := by
  obtain ⟨x, hpolyDom, hri⟩ := hdom_ri
  have hr (i) (hi : i ∉ Ipoly) := Set.mem_iInter.mp hri ⟨i, hi⟩
  apply (convexFunctionClosure_sum_of_mixed_domain f hproper x _ _).symm
  · intro i
    by_cases hi : i ∈ Ipoly
    · exact Set.mem_iInter.mp hpolyDom ⟨i, hi⟩
    · exact (euclideanRelativeInterior_subset_closure n _).1 (hr i hi)
  · intro i
    by_cases hi : i ∈ Ipoly
    · exact Or.inl ((properConvexFunction_closed_iff_lowerSemicontinuous (hproper i)).mpr
        (lowerSemicontinuous_of_polyhedral_epigraph (f i) (hpoly i hi)))
    · exact Or.inr (hr i hi)
