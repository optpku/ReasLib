/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite

/-! # Exact derived direct image for finite morphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleDerived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (π : X ⟶ Y) [IsFinite π]
variable {A : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
  {B : Sheaf (smallEtaleTopology Y) CommRingCat.{u}}

end AlgebraicGeometry.AlgebraicSpace.EtaleDerived
