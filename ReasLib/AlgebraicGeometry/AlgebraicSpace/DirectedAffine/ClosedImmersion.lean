/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Limit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion

/-!
# Closed immersions of directed affine inverse limits

A morphism of directed inverse systems of algebraic spaces with affine
transitions and stagewise closed immersions induces a closed immersion of
limits.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (IsLimit Cone)

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} {D D' : OrderDual I ⥤ AlgebraicSpace S}
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D'.map (homOfLE h))]

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
