/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.TopologyComparison

/-!
# Topology comparisons as morphisms of sites

The identity functor becomes a morphism of sites whenever the source topology
has no more covering sieves than the target topology.
-/

@[expose] public section

universe u v

namespace CategoryTheory.IsMorphismOfSites

variable {C : Type u} [Category.{v} C] {J J' : GrothendieckTopology C}

end CategoryTheory.IsMorphismOfSites
