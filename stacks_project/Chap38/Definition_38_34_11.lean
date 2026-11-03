/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.H.Affine
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

variable {T : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine T]

/- Definition 38.34.11 (1): a finite affine family is an h covering exactly
when its maps are of finite presentation and a standard ph covering refines it. -/

/- Definition 38.34.11 (2): a finite affine family is an h covering exactly
when its maps are of finite presentation and it is a V covering. -/

