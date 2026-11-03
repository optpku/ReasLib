/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Identity.Cotangent
import StacksCheckRecall

/-!
# The identity predeformation category and its miniversal bases

The identity category satisfies Schlessinger's conditions and has zero tangent
space. Its minimal versal bases are the formally smooth complete local algebras
with the canonical cotangent identifications.
-/

@[expose] public section

open CategoryTheory IsLocalRing Algebra.H1Cotangent KaehlerDifferential
open FormalObject

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Example 90.15.8 -/

#check (ArtinianLocalAlgCat.identityTotal_eq Λ k :
  ArtinianLocalAlgCat.identityTotal Λ k =
    ULiftHom.{u + 1} (ArtinianLocalAlgCat Λ k))

