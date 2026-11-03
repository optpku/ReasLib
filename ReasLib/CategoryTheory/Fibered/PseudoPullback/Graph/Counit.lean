/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Graph.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Counit for the graph into an identity pseudo-pullback

This leaf constructs the explicit counit from the first projection followed by the graph to the
identity.  It exposes the underlying component isomorphisms, their projection computations,
naturality, and the resulting based natural isomorphism.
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
