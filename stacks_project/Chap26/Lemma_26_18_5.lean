/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Topology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) (s : S)

/- Lemma 26.18.5: the residue-field fiber square and the stalk-base-change square remain
pullbacks on underlying spaces. -/

/- The horizontal embedding consequences and generic one-sided criteria are reusable glue. -/
#check (f.fiberι s).isEmbedding
#check (pullback.snd (S.fromSpecStalk s) f).isEmbedding

end AlgebraicGeometry
