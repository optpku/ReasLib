/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubset.Proper.Mapping
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 75.7.5 (1), closedness: if `X` and `Y` are locally of finite type over `B`,
`f : X ⟶ Y` is a morphism over `B`, `Y` is separated over `B`, and `T ⊆ Points X` is
closed and proper over `B`, then `Points.map f '' T` is closed in `Points Y`. -/

/- Lemma 75.7.5 (1), properness: under the same hypotheses, the exact closed image
`Points.map f '' T` is proper over `B`. -/

/- Lemma 75.7.5 (2): if `f` is universally closed over `B` and `T ⊆ Points X` is
closed and proper over `B`, then the exact closed image `Points.map f '' T` is
proper over `B`. -/

/- Lemma 75.7.5 (3): if `f : X ⟶ Y` is proper over `B` and `T ⊆ Points Y` is
closed and proper over `B`, then its exact inverse image is proper over `B`. -/

