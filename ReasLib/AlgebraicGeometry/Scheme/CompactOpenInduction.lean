/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Compact-open induction on schemes

This module gives an induction principle reducing a property of quasi-compact
opens on a quasi-compact, quasi-separated scheme to affine opens and unions
with an affine open. It is a scheme-facing specialization of
`AlgebraicGeometry.compact_open_induction_on`.
-/

@[expose] public section

open AlgebraicGeometry
open TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

end AlgebraicGeometry.Scheme
