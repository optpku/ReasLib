/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve.GlobalGeneration

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

universe u

/- Lemma 53.6.5: in Situation 53.6.2, let
`curveDualizingModule X.hom ⟶ F ⟶ Q ⟶ 0` be an exact sequence of coherent
modules. Assume that `moduleSupport Q` has topological Krull dimension zero,
that `H⁰(X, Q)` has dimension at least two over `k`, and that every submodule
of `F` mapping injectively to `Q` is zero. Then the map to `Q` induced by all
global sections of `F` is an epimorphism. -/

