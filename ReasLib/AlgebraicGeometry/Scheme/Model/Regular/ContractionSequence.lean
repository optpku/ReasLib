/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Contraction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.MinimalModel

/-!
# Contraction sequences of regular models

This module brings together the setup for morphisms of regular models and
for contracting exceptional curves. These imports supply the setting for
successive contractions toward a minimal model.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace ContractionSequence

end ContractionSequence

namespace IsContractionSequence

end IsContractionSequence

end AlgebraicGeometry.Scheme.Hom
