/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityRelocalization

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
open Etale.SpacesToBig

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)

/- Lemma 73.4.7 (1): the inclusion functor from the spaces-étale site of `Y` to
the big étale slice over `X` is cocontinuous. -/

/- Lemma 73.4.7 (2): the relocalization induces a morphism from the small étale
topos of `Y` to the big étale slice topos over `X`. -/

/- Lemma 73.4.7 (3): inverse image is computed by evaluating on the same
étale algebraic space viewed over `X`. -/

/- Lemma 73.4.7 (4): lower shriek is left adjoint to inverse image. -/

/- Lemma 73.4.7 (5): lower shriek preserves fibre products. -/

/- Lemma 73.4.7 (6): lower shriek preserves equalizers. -/

end AlgebraicGeometry.AlgebraicSpace
