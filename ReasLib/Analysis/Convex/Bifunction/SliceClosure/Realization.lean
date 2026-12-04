module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Conjugate.Concave
public import ReasLib.Analysis.Convex.Conjugate.Coordinate

@[expose] public section

namespace Bifunction

variable {m n : ℕ}

/-- The biconjugate in the parameter of the Fenchel pairing of a bifunction. -/
noncomputable def parameterBiconjugatePairing (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (p : Fin n → ℝ) : EReal :=
  ERealConvex.concaveConjugate
    (ERealConvex.concaveConjugate (fun v => ERealConvex.fenchelConjugate (F v) p)) u

/-- A closed convex bifunction, without bottom values, realizes the primal and adjoint
pairings of an ordered pair of saddle kernels. -/
def RealizesClosurePair (F L U : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ClosedConvexBifunction F ∧ (∀ u x, F u x ≠ ⊥) ∧
    (∀ u p, L u p = ERealConvex.fenchelConjugate (F u) p) ∧
    ∀ u p, U u p = parameterBiconjugatePairing F u p

/-- Unique realization of both canonical closure pairs for concave-convex kernels,
under the finiteness hypotheses on their respective primal representatives. -/
structure HasCanonicalClosureRealizations (m n : ℕ) : Prop where
  upper : ∀ K : (Fin m → ℝ) → (Fin n → ℝ) → EReal, IsConcaveConvexOn Set.univ Set.univ K →
    (∀ u x, K u x ≠ ⊥) →
    let L := convexClosureInSecond (concaveClosureInFirst K)
    ((∀ u x, L u x ≠ ⊥) ∧ ∀ u x, L u x ≠ ⊤) →
      ∃! F, RealizesClosurePair F L (concaveClosureInFirst L)
  lower : ∀ K : (Fin m → ℝ) → (Fin n → ℝ) → EReal, IsConcaveConvexOn Set.univ Set.univ K →
    (∀ u x, K u x ≠ ⊥) →
    let U := concaveClosureInFirst (convexClosureInSecond K)
    let L := convexClosureInSecond U
    ((∀ u x, L u x ≠ ⊥) ∧ ∀ u x, L u x ≠ ⊤) →
      ∃! F, RealizesClosurePair F L U

end Bifunction
