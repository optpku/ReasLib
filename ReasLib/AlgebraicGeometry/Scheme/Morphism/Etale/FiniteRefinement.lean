/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Imports for finite refinement of étale morphisms

This module re-exports open covers, finite and étale morphisms, and the
underlying maps of scheme morphisms. It also exposes the finite-presentation
API, including its pointwise formulation on affine neighborhoods and the
criterion using local finite presentation, quasi-compactness, and
quasi-separatedness.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Etale

end AlgebraicGeometry.Etale
