/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.QuotientSheaf.Restriction
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 78.19.7: restricting a groupoid in algebraic spaces over `B` along
`g : U' ⟶ U` induces an injective map of fppf quotient sheaves `U'/R' ⟶ U/R`.
It is an isomorphism if the saturation morphism
`h = s ∘ pr₁ : U' ×_{g, U, t} R ⟶ U` is surjective as a map of fppf sheaves.
This holds in particular if the singleton family `{h}` is an fppf covering,
if `g` is surjective as a map of sheaves, or if `{g}` is an fppf covering. -/

section

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
  (G : GroupoidAlgebraicSpace B) {U' : Over B} (g : U' ⟶ G.U)

end
