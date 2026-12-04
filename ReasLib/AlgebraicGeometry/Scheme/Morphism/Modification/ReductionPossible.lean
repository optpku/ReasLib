/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.Dualizing
public import ReasLib.RingTheory.Normal.ReductionPossible

/-!
# Duality and normal rings in the study of modifications

This module re-exports ordinary and derived sections of module sheaves,
dualizing complexes on schemes, and the imports for duality of modifications.
It also re-exports the ring-theoretic reduction imports used in the study of
rational singularities.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open RingedSpace.Module.Derived

universe u

namespace RationalSingularity

end RationalSingularity
