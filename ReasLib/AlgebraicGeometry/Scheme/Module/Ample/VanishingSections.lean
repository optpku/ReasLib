/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearSystem
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.OverSpec

/-!
# Vanishing sections of ample modules

This file defines the linear system of tensor-power sections vanishing on a closed subscheme and
states its eventual generation and immersion property on the open complement.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The structure morphism of the open complement of an ideal-sheaf support, obtained by
restricting a given structure morphism. -/
def openComplementToSpec {k : Type u} [Field k] {X : Scheme.{u}}
    (Z : X.IdealSheafData) (f : X ⟶ Spec (CommRingCat.of k)) :
    Z.openComplement.toScheme ⟶ Spec (CommRingCat.of k) :=
  Z.openComplement.ι ≫ f

namespace Scheme.Modules.VanishingSections

variable {X : Scheme.{u}}

variable {k : Type u} [Field k]

end Scheme.Modules.VanishingSections

namespace Scheme.Modules.IsAmple

variable {k : Type u} [Field k] {X : Scheme.{u}}

end Scheme.Modules.IsAmple

end AlgebraicGeometry
