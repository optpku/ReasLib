/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.EssentialSurjection
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.InfinitesimalQuotient

/-!
# Essential surjectivity on infinitesimal quotients

Essential surjectivity of a residue-compatible Artinian local algebra morphism
is detected both on maximal-ideal square quotients and on relative infinitesimal
quotients.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat
