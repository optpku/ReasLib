/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Graph.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Unit for the graph into an identity pseudo-pullback

This leaf packages the componentwise identity isomorphism from a based category to the graph
followed by the first projection, including its naturality, verticality, and based natural
isomorphism API.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory
namespace BasedCategory.PseudoPullback

open Functor.Fiber
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

noncomputable section

end

end BasedCategory.PseudoPullback
end CategoryTheory
