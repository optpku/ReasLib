/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Graph
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import Mathlib.Algebra.DirectSum.Ring
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic

/-!
# Transposed graphs over a field

For a morphism `f : Y ⟶ X` of schemes over a field, `SchemeOverField.transposedGraph`
is the map from the underlying scheme of `Y` to the underlying scheme of `Y × X`
obtained from the graph of `f` by exchanging the product factors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry

namespace SchemeOverField

/-- The transposed graph map is the graph map followed by exchange of the product factors. -/
noncomputable def transposedGraph {k : Type u} [Field k]
    {X Y : SchemeOverField k} (f : Y ⟶ X) : Y.left ⟶ (Y ⨯ X).left :=
  graph f ≫ (CategoryTheory.Over.prodLeftIsoPullback X Y).inv ≫
    (Limits.prod.braiding X Y).hom.left

end SchemeOverField

namespace AlgebraicCycle

end AlgebraicCycle

namespace CycleGroup

end CycleGroup

namespace ChowGroup

end ChowGroup

namespace Correspondence

end Correspondence

end AlgebraicGeometry
