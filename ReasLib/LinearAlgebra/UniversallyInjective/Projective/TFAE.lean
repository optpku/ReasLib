/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Tactic.TFAE
public import ReasLib.LinearAlgebra.UniversallyInjective.Projective

@[expose] public section

/-!
# Projective-module criteria for rings with annihilators

@stack 05GQ
-/

universe u v

namespace LinearMap.UniversallyInjective

variable {R : Type u} [CommRing R]

-- Proof strategy: prove the five-cycle with `tfae_have`.  Use
-- `iff_injective_of_projective_of_annihilator` for `(1) → (2)`; apply `(2)` to the range
-- inclusion and the universally-injective cokernel criterion for `(2) → (3)`; obtain a complement
-- from projectivity of the quotient for `(3) → (4)`; split the range of an injective
-- `R → Fin n → R` for `(4) → (5)`; and recover a nonzero annihilator from the kernel of the
-- generator map of a proper finitely generated ideal for `(5) → (1)`.  Use `ULift.moduleEquiv`
-- only to align the module universes in clauses `(4)` and `(5)`.

end LinearMap.UniversallyInjective
