/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothEssentialSurjectivity
import StacksCheckRecall

/-!
# Essential surjectivity of smooth morphisms of cofibered groupoids

A smooth morphism of categories cofibered in groupoids over `C_Λ` that is
essentially surjective on residue fibres is essentially surjective, as is its
completion.
-/

@[expose] public section

open CategoryTheory
open Functor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F G : Type v} [Category.{v} F] [Category.{v} G]

/- Lemma 90.8.8 (1): a smooth morphism of categories cofibered in groupoids over
`ArtinianLocalAlgCat Λ k` that is essentially surjective on residue fibres is
essentially surjective. -/

/- Lemma 90.8.8 (2): the completion of a smooth morphism of categories cofibered in
groupoids over `ArtinianLocalAlgCat Λ k` that is essentially surjective on residue
fibres is essentially surjective. -/

