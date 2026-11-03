/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.FlatSourceLocus
public import ReasLib.AlgebraicGeometry.GroupoidScheme.SourceLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay.Locus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.LocalAtSource
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Locus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Locality

/-!
# Standard source loci for groupoid schemes

This module specializes source-locus descent for groupoid schemes to standard properties of
scheme morphisms.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
