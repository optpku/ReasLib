/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.OverField.SplitNode
public import ReasLib.RingTheory.AdicCompletion.LocalMap

/-!
# Fibres and completions for split nodes

This module collects the scheme-theoretic imports for fibres of flat, locally
finite-type morphisms and the study of split nodes over a field. It also re-exports
the algebraic setting for maximal-ideal completions of local rings and multivariate
formal power series.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
