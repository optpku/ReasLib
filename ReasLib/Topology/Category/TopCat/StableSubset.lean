/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Category.TopCat.Subset

/-!
# Stable subspace diagrams

This module constructs the diagram of subspaces defined by a family of subsets preserved by the
transition maps of a `TopCat`-valued functor.
-/

@[expose] public section

open CategoryTheory Set TopologicalSpace

universe u v w

namespace CategoryTheory.Functor

variable {I : Type v} [Category.{w} I]
variable {F : I ⥤ TopCat.{max u v}}
variable (Z : ∀ i, Set (F.obj i))
variable (hZ : ∀ ⦃i j : I⦄ (a : i ⟶ j), Set.MapsTo (F.map a) (Z i) (Z j))

/-- The morphism on subspaces induced by a transition map preserving a chosen family of subsets. -/
def stableSubsetDiagramMap {i j : I} (a : i ⟶ j) :
    TopCat.of (Z i) ⟶ TopCat.of (Z j) :=
  TopCat.ofHom
    ⟨Set.MapsTo.restrict (F.map a) (Z i) (Z j) (hZ a),
      Continuous.restrict (hZ a) (F.map a).hom.continuous⟩

end CategoryTheory.Functor
