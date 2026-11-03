/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OverPseudofunctor

/-!
# Descent data for algebraic spaces over algebraic spaces

The canonical owner is `Pseudofunctor.DescentData` for the pseudofunctor of algebraic-space
slices. The `Chosen` view records explicit pairwise and triple fibre products built from
`ReasLibPullback.pullbackOver`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}
  (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

namespace DescentData

namespace Chosen

variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

end Chosen

end DescentData

end AlgebraicGeometry.AlgebraicSpace
