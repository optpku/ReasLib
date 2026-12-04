/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Pullback along flat quasi-finite morphisms

This module collects derived pullback for complexes with quasicoherent
cohomology, pullback of coherent sheaves, and the flat and quasi-finite morphism
interfaces. Along a flat morphism, exactness of pullback allows cohomology
sheaves of a pulled-back complex to be computed by pulling back the original
cohomology sheaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.FlatQuasiFinite

variable {U X : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived.FlatQuasiFinite
