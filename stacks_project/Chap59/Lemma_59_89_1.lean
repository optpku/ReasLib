/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.FiniteGaloisEffacement
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

/- Lemma 59.89.1: Positive-degree étale cohomology classes on a pointed smooth affine curve
vanish after compatible finite field extensions and a finite étale Galois cover split at the
point, whose group order divides a power of the coefficient annihilator. -/

