/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.PicardGroup

/-!
# The bundled Picard group

`CommRing.picardGroup` packages the Picard group of a commutative semiring as
an object of `CommGrpCat`. Its elements are isomorphism classes of invertible
modules, with tensor product as multiplication and the base semiring as the
identity class.
-/

@[expose] public section

universe u

namespace CommRing

/-- The bundled Picard group of a commutative semiring consists of isomorphism classes
of invertible modules, with multiplication induced by tensor product. -/
noncomputable def picardGroup (R : Type u) [CommSemiring R] : CommGrpCat.{u} :=
  CommGrpCat.of (Pic R)

end CommRing
