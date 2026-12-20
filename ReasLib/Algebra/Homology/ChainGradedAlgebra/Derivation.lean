/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra

/-!
# Derivations of chain-graded algebras

This file packages degree-`k` graded derivations as a submodule of the explicit
module of homogeneous linear-map families.
-/

@[expose] public section

universe u v

variable {R : Type u} [CommRing R]

namespace ChainGradedAlgebra

variable (A : ChainGradedAlgebra.{u, v} R) (k : ℤ)

/-- The graded Leibniz predicate for a homogeneous linear map of degree `k`.
The sign on a degree-`i` element is `(-1)^(k * i)`. -/
@[stacks 09PR "infrastructure: the graded Leibniz predicate"]
def SatisfiesLeibniz (D : HomogeneousMap A k) : Prop :=
  ∀ i j : ℤ, ∀ a : A.X i, ∀ b : A.X j,
    D (i + j) (A.mul i j a b) =
      A.reindex (add_right_comm i k j)
          (A.mul (i + k) j (D i a) b) +
        (k * i).negOnePow •
          A.reindex (add_assoc i j k).symm
            (A.mul i (j + k) a (D j b))

namespace SatisfiesLeibniz

end SatisfiesLeibniz

namespace Derivation

variable {A : ChainGradedAlgebra.{u, v} R} {k : ℤ}

end Derivation

end ChainGradedAlgebra
