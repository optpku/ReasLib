/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Self
public import ReasLib.RingTheory.CotangentComplex.HomologyZero
public import ReasLib.RingTheory.Extension.Cotangent.ExtOne
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv

/-!
# Low-degree extensions of the cotangent complex

The canonical comparison with the naive cotangent complex induces an additive
equivalence on first extension groups. Zeroth extensions are maps out of the
module of Kähler differentials.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory DerivedCategory HomologicalComplex ComplexShape
open CategoryTheory.Limits
open Algebra Algebra.Generators Algebra.Extension
open Algebra.CotangentComplex
open CommRingCat.Under.CotangentComplex
open scoped DerivedExt

namespace RingHom.SquareZeroExtension

variable (B : Type u) [CommRing B]

/-- The coefficient object `N[0]` in `D(Mod B)`. -/
abbrev coeffSingle (N : Type u) [AddCommGroup N] [Module B N] :
    DerivedCategory (ModuleCat.{u} B) :=
  (singleFunctor (ModuleCat.{u} B) (0 : ℤ)).obj (ModuleCat.of B N)

/-- Unfolding of `coeffSingle` as the degree-zero single object on `N`. -/
theorem coeffSingle_eq (N : Type u) [AddCommGroup N] [Module B N] :
    coeffSingle B N =
      (singleFunctor (ModuleCat.{u} B) (0 : ℤ)).obj (ModuleCat.of B N) :=
  rfl

variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

-- The public representative formulas unfold this private construction.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- The public representative formulas unfold this private construction.

-- The public representative formulas unfold this private construction.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

end SquareZeroExtension

end RingHom
