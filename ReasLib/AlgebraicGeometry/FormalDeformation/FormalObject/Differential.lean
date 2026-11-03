/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace

/-!
# Differential of a formal object

Derivations of a complete local base induce maps to the dual numbers. Pushing forward
the first maximal-adic stage along these maps defines the differential of a formal object.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt
open Functor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

noncomputable section

namespace FormalObject

end FormalObject

end
