/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Closed complements of open immersions

For an open immersion `f : X ⟶ Y`, `Scheme.Hom.closedComplement f` is the
subset of points of `Y` outside the open image of `f`. It is closed in the
underlying topological space of `Y` because that image is open.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The complement of the image of an open immersion in its target scheme. -/
def closedComplement {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] : Set Y :=
  (f.opensRange : Set Y)ᶜ

end AlgebraicGeometry.Scheme.Hom
