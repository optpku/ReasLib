/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AlgHom.FlatFiniteType.Factorisation
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

/-!
# Factorizations between discrete valuation rings

The source and target DVRs are parameters because they stay fixed under later
blowup constructions. A value of `Algebra.DVR.Factorization R L` owns only the
changing intermediate algebra and its map to `L`; properties of the composite
map `R → L`, such as weak ramification, belong on results that use them.
-/

@[expose] public section

open Ideal IsLocalRing

universe u v w

namespace Algebra

/-- Situation 16.4.1 (tag 0BJ2): the reusable factorization datum underlying a
diagram `R → A → L`, with `R → A` flat and of finite type. The invariant DVRs
`R` and `L` are parameters; hypotheses on the composite map `R → L` are kept
separate from this datum. -/
@[stacks 0BJ2]
abbrev DVR.Factorization
    (R : Type u) (L : Type v)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
    [Algebra R L] :=
  AlgHom.Factorisation.FlatFiniteType.{u, u, v, w} (Algebra.ofId R L)

namespace DVR.Factorization

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L]

/-- The factorization map induces the canonical `A`-algebra structure on `L`. -/
noncomputable instance (S : Algebra.DVR.Factorization R L) : Algebra S.mid L :=
  S.toTarget.toAlgebra

/-- The generic-center ideal, namely the kernel of the target map. -/
@[stacks 0BJ2 "generic center"]
def genericIdeal (S : Algebra.DVR.Factorization R L) : Ideal S.mid :=
  RingHom.ker S.toTarget.toRingHom

/-- The closed-center ideal, namely the inverse image of the target maximal
ideal. -/
@[stacks 0BJ2 "closed center"]
def closedIdeal (S : Algebra.DVR.Factorization R L) : Ideal S.mid :=
  Ideal.comap S.toTarget.toRingHom (maximalIdeal L)

namespace genericIdeal

end genericIdeal

namespace closedIdeal

end closedIdeal

end DVR.Factorization

end Algebra
