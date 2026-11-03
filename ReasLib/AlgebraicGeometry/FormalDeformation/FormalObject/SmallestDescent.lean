/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SubringOver.Pushforward
public import ReasLib.AlgebraicGeometry.FormalDeformation.Along
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Nilpotency
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal

/-!
# Evaluation of morphisms of formal objects in `S_x`

A morphism of formal objects over a subring inclusion may be packaged at each
Artinian truncation as an object of `SubringOver`, then pushed along the
nilpotency-stage cofibered arrow of a test map out of the complete local base
to produce an object of `S_x`.
-/

@[expose] public section

open CategoryTheory
open Functor
open Functor.SubringOver
open ArtinianLocalAlgCat CompleteLocalAlgCat IsLocalRing

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

noncomputable section

namespace Hom

namespace IsOverSubring

end IsOverSubring

namespace IsSmallestDescent

end IsSmallestDescent

end Hom

end

end FormalObject

namespace FormalObject

variable {F : Type (u + 1)} [Category.{u + 1} F]

end FormalObject
