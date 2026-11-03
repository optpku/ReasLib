/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic
public import ReasLib.AlgebraicGeometry.FormalSpectrum.CompleteDVR

/-!
# Adic formal-spectrum squares

A solid adic `Spf` square over a morphism `f : X ⟶ Y` packages a complete
discrete valuation ring `R`, a structure morphism `Spec(R) ⟶ S`, and an adic
test map `Spf(R) ⟶ Y`. An extension fills the dotted arrow after an extension
of complete discrete valuation rings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace AdicSpfSquare

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}

namespace Extension

end Extension

end AdicSpfSquare

end AlgebraicGeometry.FormalAlgebraicSpace
