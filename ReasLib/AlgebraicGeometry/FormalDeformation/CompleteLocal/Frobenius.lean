/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.AdicCompletion.Frobenius
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Smooth.Cotangent

/-!
# Smooth complete local algebras for the Frobenius residue extension

The completion at the Frobenius coordinate relations is formally smooth and
induces bijective canonical cotangent maps. Every formally smooth complete local
algebra with the same base and residue extension has dimension at least the
number of coordinates.
-/

@[expose] public section

open CategoryTheory Algebra.H1Cotangent KaehlerDifferential MvRatFunc.Frobenius

noncomputable section

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat
