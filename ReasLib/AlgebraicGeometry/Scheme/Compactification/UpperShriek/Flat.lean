/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Homothety
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative

/-!
# Upper shriek for flat morphisms

This module re-exports upper shriek homothety maps, morphisms between
separated finite type schemes over a base, and relatively perfect
complexes. Relative perfectness concerns the finiteness and Tor amplitude
of a complex with respect to the base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
