/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Torsion.Stability
public import ReasLib.RingTheory.Ideal.FiniteGeneration.PowerFamily

@[expose] public section

/-!
# Successive annihilator stability

The predicate in this file packages the repeated annihilator condition that
arises after quotienting by powers of the preceding entries of an ordered
finite family.
-/

universe u

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]

/-- The quotient by the `e`-th powers of the first `n` entries of an
ordered finite family. -/
@[stacks 07F8 "successive power quotient"]
abbrev PrefixPowerQuotient {r : ℕ} (π : Fin r → R) (e n : ℕ) :=
  R ⧸ Ideal.finPrefixPowerSpan π e n

/-- The class of the current entry modulo the `e`-th powers of all preceding
entries. -/
@[stacks 07F8 "successive quotient class"]
def prefixQuotientClass {r : ℕ} (π : Fin r → R) (e : ℕ) (i : Fin r) :
    PrefixPowerQuotient π e i.1 :=
  Ideal.Quotient.mk (Ideal.finPrefixPowerSpan π e i.1) (π i)

/-- The annihilator of one entry is stable after quotienting by the powered
preceding entries. -/
@[stacks 07F8 "successive annihilator stability at an index"]
def StableAnnihilator {r : ℕ} (π : Fin r → R) (e : ℕ)
    (i : Fin r) : Prop :=
  Module.IsTorsionStable
    (PrefixPowerQuotient π e i.1) (PrefixPowerQuotient π e i.1)
      (prefixQuotientClass π e i)

/-- An ordered finite family has stable annihilators with exponent `e` if,
after quotienting by the `e`-th powers of all preceding entries, the
annihilators of the current entry and its square agree. -/
@[stacks 07F8 "successive annihilator stability"]
def StableAnnihilators {r : ℕ} (π : Fin r → R) (e : ℕ) : Prop :=
  ∀ i : Fin r, StableAnnihilator π e i

end RingTheory.Sequence
