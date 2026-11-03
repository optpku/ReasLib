/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisEquivalence
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 58.2.2: for a field `K` with chosen separable closure `Ksep`, the geometric-fiber
functor from schemes étale over `Spec K` to discrete continuous `Gal(Ksep/K)`-sets is an
equivalence of categories. -/

