/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular.Basic

/-!
# Morphisms of regular models

This module re-exports the regular model setup for smooth curves over the
fraction field of a discrete valuation ring. It also opens the
`IsModelMorphism` namespace for morphisms between such models.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace IsModelMorphism

end IsModelMorphism

end AlgebraicGeometry.Scheme.Hom
