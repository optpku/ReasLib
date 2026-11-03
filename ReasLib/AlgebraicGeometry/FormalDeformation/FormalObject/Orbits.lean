/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.GroupTheory.GroupAction.Defs
public import ReasLib.RingTheory.Derivation.Action
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Action
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Differential

/-!
# Orbits of the differential of a formal object

The differential of a formal object is equivariant for residue-field derivations.
Orbit bijectivity consists of orbit surjectivity and orbit injectivity.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace FormalObject

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

noncomputable section

end

end FormalObject
