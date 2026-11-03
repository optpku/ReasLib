/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.ResidueMap
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Smooth
public import ReasLib.RingTheory.Kaehler.ExtendedConormal

/-!
# Smooth complete local algebras with canonical cotangent identifications
-/

@[expose] public section

open CategoryTheory Algebra.H1Cotangent KaehlerDifferential

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat
