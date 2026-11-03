/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import ReasLib.AlgebraicGeometry.Scheme.Over.Pseudofunctor

/-!
# Descent data for schemes over schemes

The canonical owner is `Pseudofunctor.DescentData` for the pseudofunctor of scheme slices.
The `Chosen` view records explicit pairwise and triple pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme

variable {I : Type v} {S : Scheme.{u}}

namespace DescentData

variable (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S)

namespace Chosen

variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

end Chosen

end DescentData

end AlgebraicGeometry.Scheme
