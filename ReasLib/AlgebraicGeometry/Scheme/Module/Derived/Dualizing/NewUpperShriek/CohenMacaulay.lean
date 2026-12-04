/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.LocallyShiftedSingle
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.FlatQuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay

/-!
# Cohen–Macaulay morphisms and exceptional inverse image

This module re-exports the flat quasi-finite exceptional inverse image imports
and the framework for complexes that are locally shifts of modules in degree zero.
It also exposes the pointwise and global definitions of a Cohen–Macaulay morphism,
using flatness and Cohen–Macaulayness of the local rings of its fibers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

namespace AlgebraicGeometry.Scheme.NewUpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
variable {ωS : RingedSpace.ModuleDerived S.toRingedSpace} 

end AlgebraicGeometry.Scheme.NewUpperShriekAssignment
