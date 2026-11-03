/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Cotangent
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Instances
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.InverseLimit
public import ReasLib.AlgebraicGeometry.FormalDeformation.Filtration

/-!
# Inverse limits of surjective towers in `C_Λ`

A surjective sequence in `ArtinianLocalAlgCat` with bounded cotangent rank has
inverse limit an object of `CompleteLocalAlgCat`, and the kernels of the
projections define the maximal-adic topology.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

variable (A : ℕ → ArtinianLocalAlgCat Λ k) 

end CompleteLocalAlgCat
