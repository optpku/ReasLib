/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BoundedCoherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom
open DerivedCategory.TStructure
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/- Lemma 57.5.2: for a field `k`, a natural number `n`, and
`K : Scheme.DerivedQCoh (scheme k n)`, bounded coherent cohomology is equivalent
to finite total `k`-dimension after tensoring with every perfect object, after
derived Ext from every perfect object, and for the twists `twistingSheaf k n d`
with `d : Fin (n + 1)`. -/

end AlgebraicGeometry.ProjectiveSpace

end
