/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.QuasiSection.Morphism
public import ReasLib.AlgebraicGeometry.QuasiSection.Dedekind
public import ReasLib.AlgebraicGeometry.QuasiSection.Examples
public import ReasLib.AlgebraicGeometry.QuasiSection.Counterexample
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CommRingCat

noncomputable section

namespace AlgebraicGeometry

/- Remark 111.34.9 (1): Exercise 111.34.7 produces a finite surjective morphism
`GoldenIntegerQuasiSection.scheme ⟶ Spec (of ℤ)` over the localized affine line,
so `GoldenIntegerQuasiSection.ambientToSpecInt` has a quasi-section. -/

/- Remark 111.34.9 (2): Exercise 111.34.8 produces a finite surjective closed
subscheme of `FpTAwayAffineLine.total p` over `Spec (Polynomial (ZMod p))`, so
`FpTAwayAffineLine.toBase p` has a quasi-section. -/

/- Remark 111.34.9 (3): if `A` is an excellent Dedekind domain whose residue
fields at maximal ideals are algebraic over finite fields and whose finite
integral closures have torsion Picard groups, then every flat surjective morphism
of finite type to `Spec (of A)` with geometrically irreducible generic fibre has
a quasi-section. -/

/- The criterion specializes to finite Dedekind extensions of the two basic arithmetic rings. -/

/- Remark 111.34.9 (4): Goldman constructed a Dedekind domain with finite residue
fields at maximal ideals whose Picard group is not torsion. -/

/- Remark 111.34.9 (5): the quasi-section existence theorem fails for the
spectrum of a Goldman Dedekind domain: some flat surjective morphism of finite
type with geometrically irreducible generic fibre has no quasi-section. -/

/- Remark 111.34.9 (6): Exercise 111.34.10 is a geometric example over
`Polynomial ℂ` where a quasi-section fails. -/

end AlgebraicGeometry
