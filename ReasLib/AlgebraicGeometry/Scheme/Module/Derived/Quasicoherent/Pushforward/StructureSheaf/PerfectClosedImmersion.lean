/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Perfect complexes and closed immersions

This module reexports perfect derived modules on ringed spaces and the
derived category of modules with quasicoherent cohomology over a
pushed-forward structure sheaf, including restriction of scalars to the
base scheme. It also exposes closed immersions and perfect ring maps,
which combine pseudo-coherence with finite Tor dimension.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
