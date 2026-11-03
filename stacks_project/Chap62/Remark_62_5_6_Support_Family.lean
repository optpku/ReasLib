/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers

/-!
# Families of cycles on scheme-theoretic fibres

The family type, fibrewise dimension function, and conversion to algebraic
cycles are provided by the shared mathematical owner.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f] {r : ℤ}

#check (AlgebraicGeometry.Scheme.Hom.fiberCycleDimension :
  (f : X ⟶ S) → [LocallyOfFiniteType f] → (s : S) → f.fiber s → ℤ)

end AlgebraicGeometry.Scheme.Hom
