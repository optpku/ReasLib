/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Family
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

variable {S S' Y : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S'}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}
variable {base : S' ⟶ S}
variable
  (φ φ' : SemiRepresentableFamily.Over.Hom
    (SemiRepresentableFamily.Over.map (Over.map base) 𝒰) 𝒱)

variable [Small.{u} 𝒰.index] [Small.{u} 𝒱.index]

/- Lemma 35.34.8 (Pullback of descent data for schemes over families) (1): the pullback
construction acts componentwise by pullback along the maps of the family morphism. -/

/- Lemma 35.34.8 (Pullback of descent data for schemes over families) (2): the transition
maps are the pseudofunctorial pullbacks of the corresponding transition maps. -/

/- Lemma 35.34.8 (Pullback of descent data for schemes over families) (3): componentwise
pullback defines a contravariant functor from descent data on the target family to descent data
on the source family. -/

/- Lemma 35.34.8 (Pullback of descent data for schemes over families) (4): two family
morphisms over the same base map induce canonically isomorphic pullback functors. -/

/- Lemma 35.34.8 (Pullback of descent data for schemes over families) (5): under the
coproduct equivalences, family pullback agrees with singleton-family pullback along the induced
map of coproducts. -/

