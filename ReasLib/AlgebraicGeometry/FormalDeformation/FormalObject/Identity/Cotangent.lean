/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Identity
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Existence
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.ResidueMap
public import ReasLib.RingTheory.Kaehler.ExtendedConormal

/-!
# Cotangent comparisons for identity formal objects

Minimal versal objects of the lifted identity projection have formally smooth
bases and canonical cotangent identifications. Conversely these identifications
make the truncation object minimal versal, and determine its base up to isomorphism.
-/

@[expose] public section

open CategoryTheory IsLocalRing Algebra.H1Cotangent KaehlerDifferential
open FormalObject

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FormalObject

end FormalObject

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat
