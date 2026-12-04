/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.CategoryTheory.Limits.Over.Products

/-!
# Imports for surface rationality

This module re-exports birational equivalence, smooth morphisms and algebraically
closed fields, together with projective hypersurfaces and genus for smooth
projective curves. It also exposes schemes over a field and products in over
categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve

namespace AlgebraicGeometry.ProjectiveSpace.Hypersurface

end AlgebraicGeometry.ProjectiveSpace.Hypersurface
