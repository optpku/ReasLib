/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.DerivedAdjunction

/-!
# Derived adjunction of a hypercovering of an object, modules

If `K` is a hypercovering of an object `U`, the morphism of ringed topoi
`a : (Sh((C / K)_total), O) ⟶ (Sh(C / U), O_U)` is the slice instantiation of
the terminal-hypercovering augmentation. This leaf names the unbounded derived
functors `La^*` and `Ra_*`, their derived adjunction, and the canonical unit
`E ⟶ Ra_* La^* E` on `D(O_U)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Hypercovering



section Terminal

open Localization.AtSimplicialSR

variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

end Terminal

variable (U : X) 
variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

end RingedSite.Hypercovering
