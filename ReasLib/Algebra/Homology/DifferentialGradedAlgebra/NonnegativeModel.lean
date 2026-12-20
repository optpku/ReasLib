/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Chain
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Predifferential

/-!
# The extension-by-zero model of a nonnegative chain DGA

Restricting a strictly commutative chain DGA to natural degrees and extending those pieces by
zero gives a canonical chain-graded algebra.  Its differential is explicit, and square-zero
assembles it into a chain DGA.  There is a canonical map from this model to the original DGA;
when the original DGA is nonnegative, that map is a homology isomorphism in every degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The differential from a positive natural piece into the preceding piece of the
extension-by-zero grading. -/
def modelPositiveDifferential (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative]
    (n : ℕ+) :
    A.nonnegativePart.toChainGradedAlgebra.X (n : ℕ) →ₗ[R]
      A.nonnegativePart.toChainGradedAlgebra.X (((n : ℕ) : ℤ) + (-1)) :=
  (A.nonnegativePart.toChainGradedAlgebra.reindex
      (positiveDifferential_index n).symm).comp
    (A.nonnegativeDifferential n)

/-- The degree-`-1` map on the extension-by-zero grading induced by the original chain
differential. -/
def modelPredifferentialMap (A : ChainDGAlgebra.{u, v} R) [A.IsStrictlyCommutative] :
    ChainGradedAlgebra.HomogeneousMap A.nonnegativePart.toChainGradedAlgebra (-1)
  | .ofNat 0 => 0
  | .ofNat (n + 1) => A.modelPositiveDifferential ⟨n + 1, Nat.zero_lt_succ n⟩
  | .negSucc _ => 0

namespace Augmentation

variable {A : ChainDGAlgebra.{u, v} R} {S : Type v} [CommRing S] [Algebra R S]

end Augmentation

end ChainDGAlgebra
