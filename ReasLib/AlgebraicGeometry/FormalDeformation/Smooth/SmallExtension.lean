/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Factorization

/-!
# Smoothness from small-extension lifts

A morphism of categories cofibered in groupoids over `ArtinianLocalAlgCat Λ k` is
smooth when its infinitesimal lifting property is tested on small extensions.
-/

@[expose] public section

open CategoryTheory

universe u v w v' w'

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor
