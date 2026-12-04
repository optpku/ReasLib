/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification

/-!
# Derived modules and modifications

This module collects the tools for working with perfect complexes on schemes in the
setting of modifications, the proper birational morphisms between integral schemes.
It re-exports cochain-complex boundedness, derived pullback, finite locally free
representatives and their ranks, and the imports for base change of envelopes.
-/

@[expose] public section

open CategoryTheory ComplexShape

universe u v

namespace AlgebraicGeometry.ChernClass

end AlgebraicGeometry.ChernClass
