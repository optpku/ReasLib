/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.TripleEulerCharacteristic
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Modules.CoherentTriple CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

/- Lemma 52.25.3: the Euler characteristic is additive along a short exact sequence of
coherent triples. -/

