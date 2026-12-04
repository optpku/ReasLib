/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Slicing.Separable
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Smooth.ClosedPoints

/-!
# Étale neighbourhoods and smooth morphisms

This module re-exports the theory of pointed étale neighbourhoods, including elementary
neighbourhoods that induce an isomorphism on residue fields at the chosen point.
It also brings together imports for slicing smooth morphisms at fibre points with
separable residue-field extensions and for closed points of smooth schemes over fields.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Smooth

end AlgebraicGeometry.Smooth
