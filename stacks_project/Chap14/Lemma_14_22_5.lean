/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Counit.Abelian
public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Tower.Mono
public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Tower.Colimit
import StacksCheckRecall

/-!
@stack 0193

# Source-facing recall for Lemma 14.22.5

The canonical skeleton tower of a simplicial object in an abelian category has monomorphic
transitions and colimit the original simplicial object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Skeleton

variable {A : Type u} [Category.{v} A] [Abelian A]

variable (V : SimplicialObject A)

/- Lemma 14.22.5 (1): `V` is the colimit of its canonical skeleton tower. -/

/- Lemma 14.22.5 (2): every transition in the skeleton tower is monomorphic. -/

end CategoryTheory.SimplicialObject.Skeleton
