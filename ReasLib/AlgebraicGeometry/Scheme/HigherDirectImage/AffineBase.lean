/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine

/-!
# Higher Direct Images over an Affine Base

This module records the comparison between global cohomology and degree-zero cohomology of
higher direct images for quasi-compact, quasi-separated morphisms with affine target.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HigherDirectImage

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.HigherDirectImage
