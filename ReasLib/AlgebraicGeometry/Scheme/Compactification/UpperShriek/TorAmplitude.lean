/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.TorAmplitude
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.FiberDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

/-!
# Upper shriek and relative Tor amplitude

This module re-exports the module-category inputs for upper-shriek Tor amplitude
and relative Tor dimension for derived modules on ringed spaces. It also gathers
local fiber dimensions and the relative dimension conditions for locally
finite-type morphisms of schemes.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
