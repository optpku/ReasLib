/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Compactification
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Regularity
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Regular
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper

/-!
# Compactifications of normalized field-extension components

This module records componentwise smooth projective compactifications of normalized base changes
of one-dimensional schemes after finite purely inseparable field extensions.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension.Normalization

end AlgebraicGeometry.FieldExtension.Normalization
