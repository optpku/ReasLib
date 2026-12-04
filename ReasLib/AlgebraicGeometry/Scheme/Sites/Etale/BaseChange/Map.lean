/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Set
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Base-change maps for étale sheaves

This module re-exports the base-change map for set-valued sheaves on small
étale sites and the adjunction mate construction that compares inverse
image after direct image with direct image after inverse image. It also
brings in the derived étale functor setup and kernels.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {W X Y S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.BaseChange

end
