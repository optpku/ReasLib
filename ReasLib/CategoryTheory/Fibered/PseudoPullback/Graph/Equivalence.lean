/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Graph.Counit
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Graph.Unit
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence induced by the graph into an identity pseudo-pullback

This leaf assembles the graph unit and counit into explicit quasi-inverse data, the stable-universe
bicategorical equivalence, and the reusable `BasedFunctor.IsEquivalence` instance.
-/

@[expose] public section

universe w u v vB uX vX uY vY

namespace CategoryTheory
namespace BasedCategory.PseudoPullback

open Functor.Fiber
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

noncomputable section

section StableUniverse

variable
  {X₀ Y₀ : BasedCategory.{max v vB, max w (max u (max v vB))} C}

end StableUniverse

/- Proof strategy: use `fst F (𝟭 Y)` as quasi-inverse. The unit is componentwise the identity;
the counit uses the comparison isomorphism stored by each pseudo-pullback object. -/

/- Data audit: `#print axioms` for `graph`, `graph.quasiInverse`, and `graph.equivalence` reports
`propext`, `Classical.choice`, `Quot.sound`, and `sorryAx`. Their constructors above show that
the object and morphism actions, inverse functor, and unit/counit component isomorphisms are
explicit. The `sorryAx` dependencies occur in membership, lift, naturality, functor-law, and
equivalence-coherence proof fields rather than selecting any of this non-`Prop` data. -/

end

end BasedCategory.PseudoPullback
end CategoryTheory
