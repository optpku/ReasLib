/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Variety.AffinePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Variety.ProjectivePresentation

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Definition 33.26.1

An affine, projective, quasi-projective, proper, or smooth variety is a variety whose underlying
scheme or structure morphism has the corresponding property. Affine, projective, and
quasi-projective varieties admit the stated affine- or projective-space presentations.
-/

