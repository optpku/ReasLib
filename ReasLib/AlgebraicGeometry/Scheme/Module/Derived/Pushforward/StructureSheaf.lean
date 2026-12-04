/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.FlatCoefficients

/-!
# Structure sheaves and derived pushforward

This module re-exports the interfaces for Tor-amplitude, derived
restriction to opens, and perfect pushforward with flat coefficients.
It also makes available global sections of proper schemes over fields
and fiber degrees, measured by the rank of the fiber's global-sections
algebra over the residue field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived

namespace AlgebraicGeometry.Scheme.Hom

namespace StructureSheaf

end StructureSheaf

end AlgebraicGeometry.Scheme.Hom
