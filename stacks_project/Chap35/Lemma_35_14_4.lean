/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 35.14.4 (1): in a commutative triangle `f ≫ q = p`, syntomicity descends
from `p` to `q` along a surjective syntomic morphism `f`. -/

/- Lemma 35.14.4 (2): in a commutative triangle `f ≫ q = p`, smoothness descends
from `p` to `q` along a surjective smooth morphism `f`. -/

/- Lemma 35.14.4 (3): in a commutative triangle `f ≫ q = p`, étaleness descends
from `p` to `q` along a surjective étale morphism `f`. -/

