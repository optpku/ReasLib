/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.H0.OfModule
import Mathlib.Tactic.CrossRefAttribute

/-!
# The canonical formal-gluing adjunction

The canonical formal-gluing functor is left adjoint to degree-zero sections.
The counit is built from the two literal projections of the defining
degree-zero kernel: its global projection is transposed across extension and
restriction of scalars, while each source-local projection is localized.

The categorical facade uses `FormalGluing.{u, w, w}`: the indexing type and
the gluing-module carriers lie in `Type w`, while degree-zero sections lie in
`ModuleCat.{max u w} R`.

@stack 0H77
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u w

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type w} {φ : R →+* S} {f : ι → R}

end LocalizedModule.Away.FormalGluing
