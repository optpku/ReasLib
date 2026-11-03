/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative diagonal construction

This module owns the explicit relative diagonal of a based functor. Object and
morphism projection formulas are provided by `Computations`.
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

/- Proof strategy: reflexivity. -/

/- Proof strategy: eliminate `comm` and use the canonical identity `IsHomLift` instance for the
based functor `BasedFunctor.ofFunctor F comm`. -/

/- Proof strategy: apply `Functor.Fiber.hom_ext` and simplify identities. -/

/- Proof strategy: both comparison components are identities, so simplify the square. -/

/- Proof strategy: use the canonical `Functor.IsHomLift.map` instance. -/

/- Proof strategy: apply `PseudoPullback.hom_ext`; both component equalities are identities. -/

/- Proof strategy: apply `PseudoPullback.hom_ext`; both components reduce to composition in `S`. -/

/- Proof strategy: apply functor extensionality; the stored base object and base map are exactly
`p.obj X` and `p.map f`. -/

end RelativeInertia.Implementation
end

namespace BasedFunctor

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open Functor.Fiber

variable {X Y : BasedCategory C}

end BasedFunctor

end CategoryTheory
