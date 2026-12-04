/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.TorAmplitude
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Exceptional inverse image for flat quasi-finite morphisms

This module groups relative flatness, quasi-finiteness, and the Tor-amplitude
interface for exceptional inverse image. These are the hypotheses and tools for
studying exceptional inverse image along flat morphisms with finite fibers in
the construction over a Noetherian base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom

universe u

namespace AlgebraicGeometry.Scheme.NewUpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
variable {ωS : RingedSpace.ModuleDerived S.toRingedSpace} 

end AlgebraicGeometry.Scheme.NewUpperShriekAssignment
