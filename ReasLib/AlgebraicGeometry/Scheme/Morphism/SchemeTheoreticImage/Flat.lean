/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Flat base change of scheme-theoretic images

Kernel ideal sheaves and scheme-theoretic images commute with flat base change for
quasi-compact morphisms of schemes.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y V : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
