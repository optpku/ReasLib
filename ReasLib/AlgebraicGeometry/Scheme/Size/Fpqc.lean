/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Size
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Scheme size and the fpqc topology

This module re-exports the cardinal size of a scheme, which bounds the number
of its affine opens and the sizes of their rings of sections, along with the
associated size-bound predicate. It also re-exports the fpqc and fppf
topologies on schemes and their subcanonicality.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped Cardinal AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
