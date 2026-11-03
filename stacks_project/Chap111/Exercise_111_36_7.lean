/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.PrincipalOpenExtension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.ClosedImmersionExtension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.PrincipalOpenExtension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Opens

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Exercise 111.36.7 (1): on `X = Spec R`, every quasi-coherent module `𝒢` on the open
subscheme `D(f)` is isomorphic to the restriction of some quasi-coherent module `ℱ` on `X`. -/

/- Exercise 111.36.7 (2): on `X = Spec R`, if `i : Spec (CommRingCat.of (R ⧸ I)) ⟶ X` is the
closed immersion associated to an ideal `I`, every quasi-coherent module `𝒢` on
`Spec (CommRingCat.of (R ⧸ I))` is isomorphic to `(pullback i).obj ℱ` for some quasi-coherent
module `ℱ` on `X`. This is silly because `ℱ = (pushforward i).obj 𝒢` works via the
closed-immersion counit isomorphism. -/

/- Exercise 111.36.7 (3): if `R` is Noetherian, every coherent module `𝒢` on the open subscheme
`D(f)` is isomorphic to the restriction of some coherent module `ℱ` on `Spec R`. -/

end AlgebraicGeometry.Scheme.Modules
