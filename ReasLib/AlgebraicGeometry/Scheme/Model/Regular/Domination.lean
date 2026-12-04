/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular.ContractionSequence
public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular.Uniqueness

/-!
# Domination of regular models

This module reexports the contraction-sequence and uniqueness material for
regular models of curves. The imports bring together morphisms of regular
models and exceptional-curve contractions with the model-existence,
arithmetic-genus, and projective-morphism material used to study uniqueness.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
