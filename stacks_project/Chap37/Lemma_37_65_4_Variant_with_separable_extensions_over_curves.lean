/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.ReducedFiber.Curve.Separable
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

/- Lemma 37.65.4 (Variant with separable extensions over curves): for a flat finite-type
morphism `f : X ⟶ S`, where `S` is Nagata, integral, regular, and one-dimensional and the
residue fields at generic points of the generic fibre are separable over `S.functionField`,
the finite function-field extension producing a normalized base change smooth in codimension
zero can be chosen separable. -/

