/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.GenericPoints

@[expose] public section

/-!
# Finite neighborhoods from generic quasi-finiteness

This module gives criteria ensuring that a proper morphism becomes finite over a neighborhood of
a target point with a low-dimensional Noetherian local ring.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
