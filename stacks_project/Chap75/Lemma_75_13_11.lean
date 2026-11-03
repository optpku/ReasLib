/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.TensorComparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure

noncomputable section

universe u

/- Lemma 75.13.11 (1): the canonical map from the derived tensor product with an internal Hom
to the internal Hom into the derived tensor product is an isomorphism when its source `M` is
perfect. -/

/- Lemma 75.13.11 (2): the canonical map from the derived tensor product with an internal Hom
to the internal Hom into the derived tensor product is an isomorphism when its tensor factor
`K` is perfect. -/

/- Lemma 75.13.11 (3): the canonical map from the derived tensor product with an internal Hom
to the internal Hom into the derived tensor product is an isomorphism when `M` is
pseudo-coherent, `L` is bounded below, and `K` has finite Tor dimension. -/

