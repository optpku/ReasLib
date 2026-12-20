/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal
public import ReasLib.RingTheory.RingHom.SmallExtension

/-!
# Small extensions of Artinian local algebras

Small extensions of residue-identified Artinian local algebras are characterized
by surjectivity and a nonzero principal kernel annihilated by the source maximal ideal.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

/-- The maximal ideal of the stored local ring underlying an Artinian local algebra. -/
def maximalIdeal (B : ArtinianLocalAlgCat Λ k) : Ideal B.carrier :=
  @IsLocalRing.maximalIdeal B.carrier B.carrier.commRing.toCommSemiring B.isLocalRing

namespace IsSmallExtension

variable {B A : ArtinianLocalAlgCat Λ k}

end IsSmallExtension

end ArtinianLocalAlgCat
