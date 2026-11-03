/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import ReasLib.RingTheory.AdicCompletion.TopologicallyFiniteType
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Derived
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.InverseSystem

/-!
# Limits of adic naive cotangent complexes

The completed naive cotangent complex of a complete topologically finite type algebra is strictly
pro-isomorphic, in `D(B)`, to the inverse system of stage naive cotangent
complexes, and is a homotopy limit of that system.
-/

@[expose] public section

open Algebra.NaiveCotangent.Adic
open CategoryTheory

universe u

namespace Algebra.NaiveCotangent.Adic

variable {A B ι : Type u} [CommRing A] [noetherian : IsNoetherianRing A] [CommRing B] [Algebra A B] [Fintype ι]
variable (I : Ideal A) [finiteType : Algebra.TopologicallyFiniteType I B]
variable (P : Presentation A B I ι)

include noetherian finiteType

end Algebra.NaiveCotangent.Adic
