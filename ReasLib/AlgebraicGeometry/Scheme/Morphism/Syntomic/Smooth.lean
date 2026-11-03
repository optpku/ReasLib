/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.RingTheory.RingHom.Syntomic.Smooth
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Smooth Scheme Morphisms Are Syntomic

A smooth scheme morphism is locally standard smooth. Standard smooth ring maps are smooth, and
smooth ring maps are syntomic, so the standard smooth affine neighborhoods give the required
scheme-level syntomic witnesses.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

end AlgebraicGeometry
