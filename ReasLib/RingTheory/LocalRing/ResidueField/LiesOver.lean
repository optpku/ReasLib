/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal

@[expose] public section

/-!
# Residue-field scalar towers for lying-over primes

For a prime `P` of an `R`-algebra `S` lying over `p`, the induced map
`κ(p) → κ(P)` determines a compatible `(R ⧸ p)`-algebra structure on
`κ(P)` and scalar towers comparing the quotient rings with the residue fields.

These structures are deliberately not global instances: different
lying-over pairs can put competing algebra structures on the same carrier.
-/

universe u v

namespace Ideal.ResidueField.LiesOver

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

/-- The `(R ⧸ p)`-algebra structure on `κ(P)` obtained by composing through
the residue-field map `κ(p) → κ(P)`. -/
@[implicit_reducible, stacks 0BRJ "quotient algebra induced by a lying-over pair"]
noncomputable def quotientAlgebra
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p] :
    Algebra (R ⧸ p) P.ResidueField :=
  ((Ideal.ResidueField.map p P (algebraMap R S) (Ideal.over_def P p)).comp
    (algebraMap (R ⧸ p) p.ResidueField)).toAlgebra

end Ideal.ResidueField.LiesOver
