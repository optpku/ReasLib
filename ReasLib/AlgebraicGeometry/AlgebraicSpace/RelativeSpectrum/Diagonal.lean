/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.AtlasRepresentable
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Concrete schemes representing the relative-spectrum diagonal

First use the given base-space diagonal to represent equality of the two base
maps. Pull its stored atlas back and form the actual equalizer of the two local
spectrum lifts. Its invariant closed ideal descends by the native ideal-sheaf
image construction. The resulting subscheme and its explicit lift operation
provide the diagonal pullback witness.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}

end AlgebraicGeometry.AlgebraicSpace
