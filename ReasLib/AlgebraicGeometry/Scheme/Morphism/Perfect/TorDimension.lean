/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent
public import ReasLib.RingTheory.RingHom.Perfect.TorDimension

/-!
# Tor dimension for ringed spaces and ring maps

This module reexports derived restriction from the source structure sheaf to the
inverse image of the target structure sheaf, local finite Tor dimension on ringed
spaces, and the structure sheaf in the derived category with quasi-coherent cohomology.
It also reexports affine-local properties of scheme morphisms, including
pseudo-coherence, and the finite Tor dimension of perfect ring maps.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.PseudoCoherent

end AlgebraicGeometry.PseudoCoherent
