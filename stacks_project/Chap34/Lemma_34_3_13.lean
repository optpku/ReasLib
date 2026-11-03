/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small

/-!
# Lemma 34.3.13

This file is the source-facing compatibility surface for the reusable
small-to-big Zariski relocalization API.  The neutral owner is
`AlgebraicGeometry.Scheme.Zariski.SmallToBig`; the declarations below retain
the historical chapter names needed by later source files.
-/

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

/-- The relocalization functor from `T_{Zar}` to the big Zariski slice over `S`. -/
abbrev smallZariskiToBigZariskiFunctor : T.smallZariskiSite ⥤ S.bigZariskiSite :=
  Zariski.SmallToBig.relocalizationFunctor f

/- Lemma 34.3.13 (1): the relocalization functor is cocontinuous. -/

/- Lemma 34.3.13 (2): the relocalization induces a morphism of topoi. -/

/- Lemma 34.3.13 (3): inverse image is computed on the same scheme over `S`. -/

/- Lemma 34.3.13 (4): lower shriek is left adjoint to inverse image. -/

/- Lemma 34.3.13 (5): lower shriek preserves fibre products. -/

/- Lemma 34.3.13 (6): lower shriek preserves equalizers. -/

end AlgebraicGeometry.Scheme
