/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Imports for the étale homotopy exact sequence

This module brings together exactness and the functorial maps on étale
fundamental groups from geometric fibers and scheme morphisms. It also
exports the conditions on the morphisms and fibers used in this setting:
properness, flatness, finite presentation, geometric connectedness, and
geometric reducedness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
