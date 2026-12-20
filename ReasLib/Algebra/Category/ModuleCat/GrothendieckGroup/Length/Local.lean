/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.HopkinsLevitzki
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import Mathlib.RingTheory.Length

/-!
# Length over an Artinian local ring

Over an Artinian local ring, composition length identifies the finite-module Grothendieck group
with `ℤ`.  This leaf keeps that local specialization beside the general length homomorphism.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.ModuleCat.K0

variable (R : Type u) [CommRing R] [IsArtinianRing R] [IsLocalRing R]

/-
API design: `finiteLength` remains the Artinian-general map.  Locality is introduced only for
its inverse: an integer is sent to that multiple of the residue-field class.  The explicit inverse
and both inverse laws make the resulting `AddEquiv` symmetric and keep consumers independent of
the chosen inverse hidden inside `AddEquiv.ofBijective`.  The source works in one universe; a
cross-universe statement would require a separate Grothendieck-group change-of-universe
comparison, so it is not asserted here.
-/

namespace Finite

/-- The class of the residue field in the finite-module Grothendieck group. -/
@[stacks 00JI "residue-field class in finite-module K0"]
def residueFieldClass : finite.{u, u} R :=
  finiteClass R (IsLocalRing.ResidueField R)

/-- The additive map sending an integer to that multiple of the residue-field class. -/
@[stacks 00JI "virtual residue-field classes in finite-module K0"]
def ofLength : ℤ →+ finite.{u, u} R :=
  zmultiplesHom _ (residueFieldClass R)

end Finite

namespace Finite

end Finite

end CategoryTheory.ModuleCat.K0
