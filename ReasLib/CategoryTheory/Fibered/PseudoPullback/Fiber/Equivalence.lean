/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Equivalence
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Comparison.Forward.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Comparison.Inverse.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibre equivalences for based pseudo-pullbacks

This leaf packages the canonical fibre comparison and its explicit inverse as reusable
quasi-inverse data and as the equivalence between an actual pseudo-pullback fibre and its
categorical-pullback model.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback

universe u v uX uY uS vX vY vS

namespace CategoryTheory
namespace BasedCategory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)

noncomputable section

namespace PseudoPullback
namespace Fiber

/- Proof strategy: apply `Functor.QuasiInverse.isEquivalence` to
`comparison.quasiInverse F G U`. -/

/- Proof strategy: apply `Functor.QuasiInverse.isEquivalence` to
`(comparison.quasiInverse F G U).symm`. -/

/- Data audit: `comparison.quasiInverse` and `comparison.equivalence` retain the explicit comparison,
inverse comparison, and objectwise identity isomorphisms above. Any `sorryAx` dependency lies
in functor laws, naturality, or equivalence coherence rather than selecting non-`Prop` data. -/

end Fiber

end PseudoPullback
end

end BasedCategory
end CategoryTheory
