/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.SmallExtension
import StacksCheckRecall

@[expose] public section

open CategoryTheory


universe u v w v' w'

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Lemma 90.8.2: a morphism `φ` of categories cofibered in groupoids over
`ArtinianLocalAlgCat Λ k` is smooth if the infinitesimal lifting property of
Definition 90.8.1 is assumed only along small extensions `B ⟶ A`. -/

