/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of identity sections for based inertia

This leaf owns the canonical based functors selecting identity automorphisms in
relative and absolute inertia. Computation lemmas belong to
`Section.Computations`.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁'

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

section IdentitySection

variable {X : BasedCategory.{v₁, u₁} C} {Y : BasedCategory.{v₁', u₁'} C}

/- Proof strategy: unfold the relative-inertia projection and the neutral section; both
composites have the same object and morphism maps. -/

/- Proof strategy: specialize `RelativeInertia.identitySection.comm` to `X.toBase`. -/

end IdentitySection

end BasedCategory
end CategoryTheory

/- Axiom audit: the public section owners store only the canonical neutral functor and a
Prop-valued commutation proof. -/
