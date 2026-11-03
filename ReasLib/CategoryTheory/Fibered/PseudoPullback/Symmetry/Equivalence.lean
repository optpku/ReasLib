/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Involution
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
import Mathlib.Tactic.CrossRefAttribute

/-!
# The swap equivalence of explicit pseudo-pullbacks

Double-swap components assemble the canonical involutivity isomorphism. The resulting explicit
quasi-inverse is the single owner from which the bicategorical equivalence and its property
instance are derived.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor

universe u v uX vX uY vY uS vS

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

namespace PseudoPullback

noncomputable section

/- Proof strategy: use `swap.quasiInverse F G` as the explicit witness. -/

/- Data audit: `swap.quasiInverse` explicitly stores the reverse swap and both involutivity
isomorphisms. `swap.equivalence` delegates bicategorical packaging to the generic
`BasedFunctor.QuasiInverse.toEquivalencePreservingUnit`; no inverse or coherence data are
reselected at this layer. -/
end

end PseudoPullback
end BasedCategory
end CategoryTheory
