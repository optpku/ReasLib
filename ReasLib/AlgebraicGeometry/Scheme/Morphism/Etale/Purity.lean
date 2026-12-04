/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Unramified
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.RingTheory.Excellent

/-!
# Imports for purity of the branch locus

This module re-exports the scheme-theoretic API for morphisms of finite
type, quasi-finite morphisms, and étale and unramified morphisms. It also
exposes normal schemes, generic points of one-dimensional components,
Krull dimension, and regular local and excellent rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom.FiniteType
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
