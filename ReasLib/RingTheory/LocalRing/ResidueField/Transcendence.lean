/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import ReasLib.RingTheory.LocalRing.ResidueField.Map

@[expose] public section

/-!
# Transcendence degree of residue-field extensions

This module packages the residue-field extension induced by a prime `P` lying over a prime `p`.
The algebra structure is named but deliberately not an instance: its ambient local-ring
construction is non-global in mathlib to avoid instance diamonds.
-/

namespace Ideal.ResidueField

universe u v w

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

/-- The cardinal-valued transcendence degree of the residue-field extension induced by
`P.LiesOver p`. -/
noncomputable def trdeg (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    [P.LiesOver p] : Cardinal :=
  -- Local instance justification (instance diamond): this is the named residue-field algebra
  -- selected by the definition and must not participate in ambient instance search.
  letI : Algebra p.ResidueField P.ResidueField := algebraOfLiesOver p P
  Algebra.trdeg p.ResidueField P.ResidueField

/-- The natural-number `Cardinal.toNat` view of `Ideal.ResidueField.trdeg`.

As with every `Cardinal.toNat` projection, this value is `0` for infinite transcendence degree. -/
noncomputable def trdegToNat (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    [P.LiesOver p] : ℕ :=
  Cardinal.toNat (trdeg p P)

end Ideal.ResidueField
