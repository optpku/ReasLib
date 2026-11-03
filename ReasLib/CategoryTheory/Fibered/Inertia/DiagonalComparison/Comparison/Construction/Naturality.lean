/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative inertia diagonal-comparison naturality

This leaf assembles the canonical object owner into a functor and a based functor.  Its private
map laws are construction obligations; the public `map.comm` and `map.naturality` equations are
the reusable naturality API for downstream pseudo-pullback arguments.
-/

open CategoryTheory
open CategoryTheory.Limits
open BasedCategory
open BasedFunctor
open scoped Bicategory

universe uC vC uS vS uS' vS'

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {S' : Type uS'} [Category.{vS'} S']
variable (F : S ⥤ S')
variable (p : S ⥤ C)
variable {p}
variable (p' : S' ⥤ C)

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RelativeInertia.Implementation

/- Proof strategy: apply `PseudoPullback.hom_ext`; the first component is
`RelativeInertia.hom.naturality f` after reassociation and the second component is the identity law. -/

/- Proof strategy: use the canonical `Functor.IsHomLift.map` instance. -/

/- Proof strategy: apply `PseudoPullback.hom_ext`; both component equalities are identities. -/

/- Proof strategy: apply `PseudoPullback.hom_ext`; both components reduce to composition in `S`. -/

/- Proof strategy: apply functor extensionality; object and morphism components retain exactly the
base object and base arrow stored by relative inertia. -/

end RelativeInertia.Implementation
end

namespace BasedFunctor

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {X Y : BasedCategory C}

end BasedFunctor

end CategoryTheory
