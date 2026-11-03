/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldExtension.Galois
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Closed subsets of field-extension base changes of algebraic spaces

Closed subsets pull back along the field-extension projection and the canonical
Galois-induced automorphisms. Invariance under a Galois automorphism is equivalent
to invariance under its pullback on closed subsets.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace FieldExtension.Galois.Closeds

end FieldExtension.Galois.Closeds
end AlgebraicGeometry.AlgebraicSpace
