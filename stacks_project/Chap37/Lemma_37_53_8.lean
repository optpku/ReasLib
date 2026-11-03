/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.ConnectedComponents
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.53.8: for a proper, flat, finitely presented morphism with geometrically
reduced fibres, the geometric fibre component count is locally constant. -/

