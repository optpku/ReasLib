/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.LocalHypercover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of augmented simplicial presheaves

This leaf records the local-hypercover hypotheses under which an augmented
simplicial presheaf has the expected homology sheaves.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits
open Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))}

namespace SimplicialObject.Augmented.IsLocalHypercover.Homology

end SimplicialObject.Augmented.IsLocalHypercover.Homology

end CategoryTheory
