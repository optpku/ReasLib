module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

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
