/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Graphs of morphisms over a field

For a morphism `f : Y ⟶ X` of schemes over `k`, `graph f` maps the underlying
scheme of `Y` into the fiber product `X ×ₖ Y`. The map is induced by `f` and the
identity of `Y`, which are compatible because `f` commutes with the structure
morphisms to `Spec k`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The graph map `(f, 𝟙 Y) : Y ⟶ X ×ₖ Y` of a morphism of schemes over a field. -/
noncomputable def graph {k : Type u} [Field k]
    {X Y : SchemeOverField k} (f : Y ⟶ X) :
    Y.left ⟶ pullback X.hom Y.hom :=
  pullback.lift f.left (𝟙 Y.left) (CategoryTheory.Over.w f)

end AlgebraicGeometry.SchemeOverField
