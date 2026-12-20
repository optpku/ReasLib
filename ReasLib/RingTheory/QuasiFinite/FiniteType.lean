/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite-type quasi-finite algebras

Mathlib's `Algebra.QuasiFinite` deliberately records finite fibers without a
finite-type hypothesis. This module defines the conjunction of finite type
and finite-fibre quasi-finiteness, together with its primewise version.
-/

universe u v

namespace Algebra.FiniteType

section

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra is finite-type quasi-finite at a prime of `S` when it is of
finite type and its localization at that prime is quasi-finite over `R`. -/
@[stacks 00PL]
def QuasiFiniteAt (q : Ideal S) [q.IsPrime] : Prop :=
  Algebra.FiniteType R S ∧ Algebra.QuasiFiniteAt R q

namespace QuasiFiniteAt

variable {R S}
variable {q : Ideal S} [q.IsPrime]

end QuasiFiniteAt

/-- An `R`-algebra is finite-type quasi-finite when it is of finite type and
has finite fibres. -/
@[stacks 00PL]
def QuasiFinite : Prop :=
  Algebra.FiniteType R S ∧ Algebra.QuasiFinite R S

namespace QuasiFinite

variable {R S}

section Composition

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

end Composition

end QuasiFinite

end

end Algebra.FiniteType

namespace Algebra.QuasiFiniteAt

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end

end Algebra.QuasiFiniteAt
