/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Basic

@[expose] public section

/-!
# Formal fibers with a field-algebra property

@stack 0BIR
@stack 0BIS

This file owns the ring-level predicates built from a
`FieldAlgebraProperty`: the formal fibers of a local ring, the `P`-ring
condition, and its prime-pair presentation.
-/

open IsLocalRing

universe u

namespace FieldAlgebraProperty

/-- A local ring has formal fibers with property `P` when every residue-field
fiber of its maximal-ideal completion has `P`. -/
@[stacks 0BIR "formal fibers with a field-algebra property"]
abbrev HoldsOnFormalFibers
    (P : FieldAlgebraProperty.{u, u}) (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ q : PrimeSpectrum A,
    P q.asIdeal.ResidueField
      (q.asIdeal.Fiber (AdicCompletion (maximalIdeal A) A))

end FieldAlgebraProperty

/-- A `P`-ring is a Noetherian ring whose completed local rings have formal
fibers with the field-algebra property `P`. -/
@[stacks 0BIR "P-rings"]
class IsPRing (P : FieldAlgebraProperty.{u, u}) (R : Type u)
    [CommRing R] : Prop extends IsNoetherianRing R where
  /-- Every fiber of `R_p → (R_p)^∧` has property `P`. -/
  satisfiesPFormalFiberCondition (p : PrimeSpectrum R)
      (q : PrimeSpectrum (Localization.AtPrime p.asIdeal)) :
      P q.asIdeal.ResidueField
        (q.asIdeal.Fiber (PrimeSpectrum.CompletedLocalRing p))

namespace FieldAlgebraProperty

/-- The prime-pair form of the formal-fiber condition for a `P`-ring. -/
@[stacks 0BIS "prime-pair formal-fiber condition"]
abbrev HoldsOnPrimePairFibers
    (P : FieldAlgebraProperty.{u, u}) (R : Type u) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, q.asIdeal ≤ p.asIdeal →
    P q.asIdeal.ResidueField
      (q.asIdeal.Fiber (PrimeSpectrum.CompletedLocalRing p))

end FieldAlgebraProperty

namespace IsPRing

variable {P : FieldAlgebraProperty.{u, u}} {R : Type u} [CommRing R]

end IsPRing
