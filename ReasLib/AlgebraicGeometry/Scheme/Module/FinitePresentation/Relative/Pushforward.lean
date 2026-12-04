/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.Algebra.Module.FinitePresentation.Relative.FiniteExtension
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Relative

/-!
# Relative finite presentation and finite pushforward

This module re-exports finite morphisms and the affine-section criterion for
relative finite presentation of scheme modules. It also brings in the algebraic
setup for comparing relative finite presentation across a finite extension of
algebras, as arises from restriction of scalars in finite pushforward.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
