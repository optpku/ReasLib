/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPseudofunctor
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Imports for descent of étale sheaves

This module reexports inverse image of sheaves of types on small
étale sites and the characterization of fppf covering families as
jointly surjective families of flat, locally finitely presented maps.
It also reexports the scheme morphism APIs for flatness, finite
presentation, integrality and properness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.EtaleSheaf

end AlgebraicGeometry.Scheme.EtaleSheaf
