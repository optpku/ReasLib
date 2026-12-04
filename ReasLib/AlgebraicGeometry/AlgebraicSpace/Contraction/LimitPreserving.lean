/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Conditions

/-!
# Directed affine limits in the contraction setting

This module re-exports the contraction functor interface and conditions for
extending presheaves from full subcategories of schemes over a base. These
conditions include Zariski descent and the requirement that directed inverse
limits of affine schemes give filtered colimits of presheaf values.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Over

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

end AlgebraicGeometry.AlgebraicSpace.ContractionSituation
