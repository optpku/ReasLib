module

public import ReasLib.Analysis.Convex.Conjugate.Family
public import ReasLib.Analysis.Convex.Conjugate.Envelope

public section

namespace ERealConvex

/-- Conjugating the convex hull of the conjugates of a proper convex family gives
the pointwise supremum of the closures of its members. -/
theorem conjugate_convexHullFamily_conjugates {n : ℕ} {ι : Sort _}
    (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) :
    fenchelConjugate (convexHullFunctionFamily fun i => fenchelConjugate (f i)) =
      fun x => sSup (Set.range fun i => convexFunctionClosure (f i) x) := by
  have hproper := fun i => proper_fenchelConjugate_of_proper n (hf i)
  have hbiconj : ∀ i, fenchelConjugate (fenchelConjugate (f i)) = convexFunctionClosure (f i) :=
    fun i => biconjugate_eq_convexFunctionClosure (f := f i) (hf i).1
  refine (fenchelConjugate_convexHullFamily _ hproper).trans ?_
  apply congrArg (fun g : ι → (Fin n → ℝ) → EReal =>
    fun x => sSup (Set.range fun i => g i x))
  exact funext hbiconj

end ERealConvex
