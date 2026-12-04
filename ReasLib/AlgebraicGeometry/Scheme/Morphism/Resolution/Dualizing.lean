/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DualizingModule
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution.Minimal
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normal.RationalSingularity

/-!
# Dualizing complexes and minimal resolutions

This module re-exports dualizing theory for modules and schemes, the affine comparison for
derived internal Hom, and the setting for relative normalization of dualizing complexes.
It also re-exports scheme fibers, ideal sheaves of effective Cartier divisors, and minimal
resolutions, through which every resolution of the same target factors. The ring-theoretic
imports collect Krull dimension and local and Nagata ring material used in the study of
rational singularities.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open scoped AlgebraicGeometry

universe u

namespace IsRationalSingularity

end IsRationalSingularity
