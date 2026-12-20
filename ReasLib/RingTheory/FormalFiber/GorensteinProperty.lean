/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws
public import ReasLib.RingTheory.Gorenstein.Ring

/-!
# Gorensteinness as a field algebra property

`FieldAlgebraProperty.gorensteinRing` holds for an algebra over a field precisely when its
underlying commutative ring is Gorenstein. This lets the formal fiber framework express
Gorensteinness for fibers viewed as algebras over residue fields.
-/

@[expose] public section

universe u v

namespace FieldAlgebraProperty

/-- Gorensteinness, viewed as an intrinsic property of an algebra over a field. -/
abbrev gorensteinRing : FieldAlgebraProperty.{u, v} :=
  fun _ R ↦ IsGorensteinRing R

end FieldAlgebraProperty

