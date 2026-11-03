/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Section.Construction

/-!
# Computations for identity sections of based inertia

This leaf exposes the underlying neutral functors and their round-trip laws;
object, automorphism, and arrow readouts live in
`Fibered/Inertia/Computations/Sections`.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁'

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

section IdentitySection

variable {X : BasedCategory.{v₁, u₁} C} {Y : BasedCategory.{v₁', u₁'} C}

/- Proof strategy: unfold `RelativeInertia.identitySection`. -/

/- Proof strategy: apply `BasedFunctor.ext` and use the neutral
`CategoryTheory.RelativeInertia.identitySection.comp_forget` theorem. -/

/- Proof strategy: unfold `Inertia.identitySection`. -/

/- Proof strategy: specialize `RelativeInertia.identitySection.comp_forget` to `X.toBase`. -/

end IdentitySection

end BasedCategory
end CategoryTheory
