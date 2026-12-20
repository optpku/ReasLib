/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

/-!
# Relative-interior qualification for Fenchel duality

For extended-real functions on `Fin n → ℝ`, `ERealConvex.guardedPrimalDifference`
agrees with `f - g` on the common effective domain of `f` and `-g` and takes
the value `⊤` elsewhere. This gives an extended-real objective for minimizing
the difference over the common domain.

`ERealConvex.RelativeInteriorQualification` requires the effective domains of
`f` and `-g` to have intersecting relative interiors in Euclidean coordinates.
Each relative interior is taken in the affine hull of its own domain, so the
condition applies to domains of lower dimension as well.
-/

namespace ERealConvex

open Classical in
/-- The primal difference `f x - g x` on the intersection of the effective domains of
`f` and `-g`, extended by `⊤` outside that intersection. -/
@[expose] public noncomputable def guardedPrimalDifference {n : ℕ}
    (f g : (Fin n → ℝ) → EReal) : (Fin n → ℝ) → EReal :=
  fun x =>
    if x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -g z) then
      f x - g x
    else
      ⊤

/-- The relative-interior qualification for a Fenchel pair holds when the coordinate
relative interiors of the effective domains of `f` and `-g` intersect. -/
@[expose] public def RelativeInteriorQualification {n : ℕ}
    (f g : (Fin n → ℝ) → EReal) : Prop :=
  (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
    euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -g z))).Nonempty

end ERealConvex
