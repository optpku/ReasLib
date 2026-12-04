/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.BaseChange

/-!
# Base-change interfaces for dualizing complexes

This module gathers locality for dualizing complexes and derived pullback
of complexes with quasicoherent cohomology. It also re-exports the
ring-theoretic base-change interface and scheme morphism interfaces for
finite type, syntomic, local complete intersection, and Gorenstein morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Scheme.DerivedQCoh

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

end AlgebraicGeometry.Scheme.IsDualizingComplex
