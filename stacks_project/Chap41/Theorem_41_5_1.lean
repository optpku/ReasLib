/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyUnramified.Lifting
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Noetherian
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory

universe u

/- Theorem 41.5.1: A locally finite type morphism to a locally Noetherian scheme is
unramified if and only if it is formally unramified. -/

/- The affine square-zero lifting characterization of formal unramifiedness. -/

