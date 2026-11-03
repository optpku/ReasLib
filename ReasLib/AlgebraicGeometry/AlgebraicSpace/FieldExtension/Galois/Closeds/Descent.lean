/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldExtension.Galois.Closeds

/-!
# Galois descent of closed subsets of algebraic spaces

For a possibly infinite Galois extension, a closed subset of the base change of
an algebraic space descends if it is invariant under every Galois automorphism.
Both image and preimage formulations of invariance are provided.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace FieldExtension.Galois.Closeds

end FieldExtension.Galois.Closeds
end AlgebraicGeometry.AlgebraicSpace
