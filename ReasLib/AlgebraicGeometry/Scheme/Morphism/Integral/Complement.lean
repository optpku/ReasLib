/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Open complement of the image of an integral morphism

An integral morphism of schemes is a closed map. `integralImageComplement`
packages the complement of its image as an open subset of the target scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The open complement of the image of an integral morphism of schemes. -/
def integralImageComplement {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] : Y.Opens :=
  ⟨(Set.range f.base)ᶜ, isOpen_compl_iff.2 (Scheme.Hom.isClosedMap f).isClosed_range⟩

end AlgebraicGeometry
