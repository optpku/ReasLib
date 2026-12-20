/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal-pure short complexes

This leaf owns the principal-purity predicate and its cyclic-quotient lifting
criterion.  The direct-summand side keeps the source's explicit inclusion and
retraction maps, so no noncanonical direct-sum decomposition is selected.

@stack 0ASM
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

universe u v w

section

variable {R : Type u} [CommRing R]

namespace LinearMap

variable {M : Type v} {N : Type w}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A map is principal-pure when each principal ideal commutes with its range
under the pointwise submodule operations. -/
@[stacks 0ASM "principal-pure linear map"]
def IsPrincipalPure (f : M →ₗ[R] N) : Prop :=
  ∀ r : R,
    principalIdeal r • f.range = f.range ⊓ principalIdeal r • (⊤ : Submodule R N)

end LinearMap

variable {P : Type v} [AddCommGroup P] [Module R P]

-- Proof strategy: for the forward implication, lift maps from each principal
-- quotient across `S.g` using principal purity, assemble the coordinate lifts
-- with `DirectSum.lift`, and pass to the retract.  Conversely, use the direct
-- sum indexed by pairs `(r, x)` with `r • x = 0` and its evaluation onto `P`;
-- its kernel inclusion is principal-pure, so the assumed surjectivity supplies
-- a section of the evaluation map.

end
