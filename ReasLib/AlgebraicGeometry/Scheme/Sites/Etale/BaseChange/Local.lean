/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map

/-!
# Small étale base-change maps

This module re-exports the small étale base-change interface from `BaseChange.Map`.
The exports include the comparison for set-valued sheaves in a cartesian square of
schemes and the categorical adjunction and derived-category interfaces for étale sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {X Y S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.BaseChange
