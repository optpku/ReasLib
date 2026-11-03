/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}} (f : T ⟶ S)

/-- Compatibility name for the small-to-big étale relocalization functor. -/
abbrev smallEtaleToBigEtaleFunctor : T.Etale ⥤ Over S :=
  Etale.SmallToBig.relocalizationFunctor f

/- Lemma 34.4.13 (1): the relocalization functor is cocontinuous. -/

/- Lemma 34.4.13 (2): the relocalization induces a morphism from the small
étale topos of `T` to the big étale slice topos over `S`. -/

/- Lemma 34.4.13 (3): inverse image is computed by evaluating on the same
étale scheme viewed over `S`. -/

/- Lemma 34.4.13 (4): lower shriek is left adjoint to inverse image. -/

/- Lemma 34.4.13 (5): lower shriek preserves fibre products. -/

/- Lemma 34.4.13 (6): lower shriek preserves equalizers. -/

end AlgebraicGeometry.Scheme
