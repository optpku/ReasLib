/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResolutionProperty
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Imports for the resolution property and finite locally free morphisms

This module re-exports the resolution property, which asks for
an epimorphism from a finite locally free module onto each finite-type
quasi-coherent module. It also re-exports finite locally free
morphisms, defined by affineness and finite local freeness of the
pushforward of the structure sheaf, and the underlying-map API for
scheme morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
