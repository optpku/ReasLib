/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open

/-!
# Locality of Deligne systems

This module relates Deligne-system presentations of a positive inverse system to those of
its restrictions to a finite open cover.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived

set_option allowUnsafeReducibility true in
-- Local declaration justification (localized automation): unfolding the open-subscheme coercion exposes the canonical Noetherian restriction instance to typeclass search.
attribute [local reducible] Scheme.Opens.toScheme

variable {X U : Scheme.{v}} {j : U ⟶ X}
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

end AlgebraicGeometry.Scheme.ModuleDerived
