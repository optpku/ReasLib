/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Affine

/-!
# Purity and projectivity for affine schemes

This file specializes the relation between relative purity and local projectivity to modules
over finitely presented algebras.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

section SpecMapFinitePresentation

-- Local instance justification (proof-local temporary data): expose the explicit spectrum-map finite-presentation theorem only while elaborating this affine corollary.

end SpecMapFinitePresentation

end AlgebraicGeometry.Scheme.Modules
