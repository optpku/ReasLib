/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Evaluation

/-!
# Strict reconstruction from fiber objects

This leaf packages evaluation and the tautological functor as strict categorical and based
isomorphisms. Their computational data live in `FiberObject.Evaluation`.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Functor

variable {S : Type uS} [Category.{vS} S]

/- Axiom audit: both functors have explicit object and morphism data. `sorryAx` is confined to
their category-of-elements membership proofs, functor laws, and the two strict inverse equations. -/

/- Axiom audit: its forward and inverse functors are the explicit evaluation and tautological
functors; deferred dependencies occur only in proof-valued laws and projection compatibility. -/

end Functor

end CategoryTheory
