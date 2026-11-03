/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.SmallToBig
import stacks_project.Chap34.Lemma_34_3_12
import stacks_project.Chap34.Lemma_34_3_14

@[expose] public section

open CategoryTheory
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}}

/- Lemma 34.3.17: the relocalization morphism associated to `f : T ⟶ S` is the
composite of the big-Zariski morphism of `f` with the relocalization at `T`. -/

end AlgebraicGeometry.Scheme
