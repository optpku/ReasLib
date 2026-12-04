/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter
public import Mathlib.Topology.KrullDimension

/-!
# Chern character and Krull dimension imports

This module re-exports the operational Chow cohomology imports for the Chern
character, including Newton polynomial evaluation and rational completion.
It also exposes Mathlib's Krull dimension theory for formulating
finite-dimensional hypotheses.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Theory

end AlgebraicGeometry.ChernClass.Theory
