/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Length
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Localization.FractionRing.Separable
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.RegularLocalRing.Domain

/-!
# Imports for reduction arguments on rational singularities

This module re-exports background on scheme cohomology and its global-sections
module structure, normal schemes, and proper birational modifications. The ring
theory imports cover complete and regular local rings, Nagata rings, integral
closure, separability of fraction-field extensions, Krull dimension, and module
length.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom

namespace RationalSingularity

namespace ReductionPossible

end ReductionPossible

end RationalSingularity
