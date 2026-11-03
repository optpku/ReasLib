/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothFunctor
public import ReasLib.CategoryTheory.Cofibered.Grothendieck

/-!
# Smoothness of morphisms induced by set-valued functors

Smoothness of a morphism between the cofibered categories associated to set-valued
functors on Artinian local algebras is equivalent to the Schlessinger lifting
property of the underlying natural transformation.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor
