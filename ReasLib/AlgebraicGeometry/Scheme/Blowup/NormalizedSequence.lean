/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Normalized

/-!
# Sequences of normalized blowups

This module collects the ingredients for iterating blowups with normalization
at each stage. It re-exports normalized blowups, normalization of locally
Noetherian schemes, regularity of schemes, and properness of morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace NormalizedBlowupSequence

end NormalizedBlowupSequence

end AlgebraicGeometry.Scheme
