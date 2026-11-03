/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor

/-!
# Dual numbers in under-categories

Residue maps, dual-number restrictions, and the dual-number pullback with its
sum and scaling morphisms over an arbitrary Artinian local algebra.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat

