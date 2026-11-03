/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.Functor
public import ReasLib.CategoryTheory.RepresentablePresheaf
public import ReasLib.AlgebraicGeometry.Scheme.WeilRestriction.ClosedImmersion

/-!
# Closed immersions and Hilbert points

This file defines the map on degree-`d` Hilbert points induced by a closed immersion of
ambient schemes over a fixed base and relates it to explicit representations of the Hilbert
functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Hilbert

variable {S : Scheme.{u}}

end AlgebraicGeometry.Hilbert
