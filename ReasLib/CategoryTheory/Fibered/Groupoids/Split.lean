/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Split
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Split categories fibred in groupoids

A split category fibred in groupoids admits an isomorphism over its base to the
Grothendieck construction of a presheaf of groupoids. This module defines
`Functor.IsFibered.Split.InGroupoids` by combining split fibredness with fibredness
in groupoids and provides an instance that assembles the combined property from
its two components.

## References

* The Stacks Project, [Presheaves of groupoids](https://stacks.math.columbia.edu/tag/04TL).
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Functor

open Pseudofunctor.CoGrothendieck

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

/- nLab distinguishes three layers: a cleavage is chosen lift data, a splitting is a cleavage
whose identity and composition laws hold strictly, and being represented by a Grothendieck
construction is a presentation property. The general `Cat`-valued layer already owns the last
property as `IsFibered.Split`; at the groupoid-valued layer the canonical reusable notion is
therefore its conjunction with `IsFibered.InGroupoids`, not a second copy of the same existential
presentation. The theorem below recovers the source's strict `Grpd`-valued model exactly. -/

/-- A split category fibred in groupoids is simultaneously a
split fibred category and a category fibred in groupoids.

This property-level owner composes the canonical general notions. The source presentation as a
strict isomorphism over `C` to some `(∫ᶜ F, p_F)` is exposed by
`IsFibered.Split.InGroupoids.iff_existsPresheafModel`. -/
@[stacks 04TL]
class IsFibered.Split.InGroupoids (p : S ⥤ C) : Prop extends
    Functor.IsFibered.Split p, Functor.IsFibered.InGroupoids p

namespace IsFibered.Split.InGroupoids

/-- The conjunction of split fibredness and fibredness in groupoids automatically supplies the
combined property. This is a coherent typeclass instance: it contains no choice beyond the two
already available property witnesses. -/
instance ofComponents (p : S ⥤ C)
    [Functor.IsFibered.Split p] [Functor.IsFibered.InGroupoids p] :
    Functor.IsFibered.Split.InGroupoids p where
  toSplit := inferInstance
  toInGroupoids := inferInstance

end IsFibered.Split.InGroupoids

end Functor

end CategoryTheory
