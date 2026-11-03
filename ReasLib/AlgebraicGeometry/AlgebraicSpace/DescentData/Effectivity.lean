/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData

/-!
# Effective descent data for algebraic spaces over algebraic spaces

Canonical descent data of an algebraic space over `X` is `ofObj`. Effectivity is
membership in the essential image of that functor. The canonical datum is
isomorphic to the pullback of the trivial identity-family datum.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.DescentData

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}

variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

variable {Xᵢ f}

namespace IsEffective

end IsEffective

end AlgebraicGeometry.AlgebraicSpace.DescentData
