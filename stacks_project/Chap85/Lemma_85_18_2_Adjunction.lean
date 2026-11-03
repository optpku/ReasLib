/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedAdjunction

/-!
# Derived adjunction of a hypercovering, modules

If `K` is a hypercovering of the terminal presheaf, the morphism of ringed topoi
`a : (Sh((C / K)_total), O) ⟶ (Sh(C), O_C)` is flat with `O = a⁻¹ O_C`. This leaf
names the unbounded derived functors `La^*` and `Ra_*`, their derived adjunction,
and the canonical unit `E ⟶ Ra_* La^* E`.

The maps `La^*` and `Ra_*` are the ToposHom derived module functors of
`toAmbient`. The derived adjunction is the total-derived pair transport of
`toAmbient.moduleAdjunction`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR



variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]

end RingedSite.Localization.AtSimplicialSR
