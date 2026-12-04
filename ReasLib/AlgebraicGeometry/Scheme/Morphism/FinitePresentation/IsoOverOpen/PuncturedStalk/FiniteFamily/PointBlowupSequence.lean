/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IsoOverOpen.PuncturedStalk.FiniteFamily
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.FinitePointSequenceSupport

/-!
# Point blowups and base change at a finite family of closed points

This module re-exports the setup for base change at a finite family of punctured stalks
alongside the scheme blowup interface for finite sequences of point blowups. It also
re-exports the reduced closed subscheme structure on the closure of a point.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FinitePresentationIsoOverOpen.puncturedStalkBaseChange

end AlgebraicGeometry.FinitePresentationIsoOverOpen.puncturedStalkBaseChange
