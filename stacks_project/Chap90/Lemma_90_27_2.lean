/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.TangentCriterion
import StacksCheckRecall

/-!
# Characterization of normalized and minimal groupoids in functors

A smooth prorepresentable groupoid in functors on `C_Λ` is normalized if and only if
`U ⟶ [U/R]` induces a bijection on tangent spaces, and it is minimal if and only if
the kernel of `TU → T[U/R]` is contained in the image of `Derivation Λ k k → TU`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat
open Functor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

/- Lemma 90.27.2 (1): a smooth prorepresentable groupoid in functors `(U, R, s, t, c)`
on `ArtinianLocalAlgCat Λ k` is normalized if and only if the morphism `U ⟶ [U/R]`
induces a bijection `TU → T[U/R]` on tangent spaces. -/

/- Lemma 90.27.2 (2): a smooth prorepresentable groupoid in functors `(U, R, s, t, c)`
on `ArtinianLocalAlgCat Λ k` is minimal if and only if the kernel of
`TU → T[U/R]` is contained in the image of `Derivation Λ k k → TU`. -/

end CategoryTheory.GroupoidInFunctors
