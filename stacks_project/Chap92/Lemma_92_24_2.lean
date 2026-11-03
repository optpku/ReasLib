/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CotangentComplex.AffineComparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Hom.CotangentComplex
open AlgebraicGeometry.tilde.ChangeOfRings
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 92.24.2. The canonical affine comparison is an isomorphism in the derived
category and is compatible with restriction to smaller affine opens. -/

/- The canonical affine comparison commutes with restriction to smaller affine
opens in the source and target. -/

