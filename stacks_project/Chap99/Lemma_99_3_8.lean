/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.Representability

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules
open DerivedCategory.TStructure Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/- Lemma 99.3.8 (1): The degree-zero cohomology-section functor of a pseudo-coherent derived module
is affine and finitely presented when all scheme pullbacks have vanishing degree-minus-one
cohomology. -/

/- Lemma 99.3.8 (2): A pseudo-coherent derived module is perfect when every scheme pullback has
vanishing negative cohomology. -/

/- Lemma 99.3.8 (3): A pseudo-coherent derived module whose scheme pullbacks have vanishing negative
cohomology has Tor-amplitude in `[0, b]` for some `b ≥ 0` on each affine étale scheme over the base.
-/

/- Lemma 99.3.8 (4): The derived degree-zero section functor of a pseudo-coherent derived module is
affine and finitely presented when every scheme pullback has vanishing negative cohomology. -/

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
