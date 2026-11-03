/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.InverseLimit
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.InverseLimit
import StacksCheckRecall

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Lemma 90.4.8. A surjective tower with bounded cotangent dimensions has a
complete local inverse limit, and its projection kernels define the maximal-adic topology. -/

