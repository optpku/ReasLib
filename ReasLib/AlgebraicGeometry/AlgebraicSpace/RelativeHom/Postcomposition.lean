/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.Basic

/-!
# Postcomposition of relative morphisms

An over-base morphism induces postcomposition on relative-morphism pairs,
presheaves, and fppf sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {Z X' X : Over B}

namespace Pair

end Pair

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
