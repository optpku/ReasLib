/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.CyclicMonotonicity
public import ReasLib.Optimization.Proximal.CoordinateProx

/-!
# Maximal monotonicity of the coordinate subdifferential

The coordinate subdifferential of a closed proper convex extended-real function
is maximal monotone. The proof uses surjectivity of the sum of the identity
and the subdifferential, supplied by the proximal construction. Consequently,
every monotone relation containing the coordinate subdifferential coincides
with it.
-/

@[expose] public section

open scoped Topology Matrix

namespace ERealConvex

/-- A monotone relation containing the coordinate subdifferential of a closed proper convex
function is contained in that subdifferential. -/
private theorem coordinateSubdifferential_ge_of_monotone_extension {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    {S : (Fin n → ℝ) → Set (Fin n → ℝ)} (hS : IsMonotoneMultivaluedMapping S)
    (hSub : (fun x => {u | IsEuclideanSubgradientAt f x u}) ≤ S) :
    S ≤ (fun x => {u | IsEuclideanSubgradientAt f x u}) :=
  ((coordinateSubdifferential_monotone f hf_proper).maximal_of_sum_surjective
    (exists_coordinateSubgradient_sum f hf_closed hf_proper)).2 hS hSub

/-- The coordinate subdifferential of a closed proper convex function is maximal monotone
under pointwise inclusion. -/
theorem coordinateSubdifferential_maximalMonotone {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) :
    Maximal IsMonotoneMultivaluedMapping (fun x => {u | IsEuclideanSubgradientAt f x u}) :=
  ⟨coordinateSubdifferential_monotone f hf_proper,
    fun {_} => coordinateSubdifferential_ge_of_monotone_extension f hf_closed hf_proper⟩

end ERealConvex
