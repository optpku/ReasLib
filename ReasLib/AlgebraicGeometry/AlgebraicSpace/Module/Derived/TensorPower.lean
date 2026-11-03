/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Dual
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor

/-! # Integral tensor powers of derived modules on algebraic spaces -/

@[expose] public section

open CategoryTheory CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- Integral multiindices for a finite list, lifted to the universe of the algebraic space. -/
abbrev tensorPowerIndex (r : ℕ) : Type u :=
  ULift.{u} (Fin r → ℤ)

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
