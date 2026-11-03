/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.NormalizationVectorFields

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.Hom
open SheafOfModules

noncomputable section

universe u

/- Lemma 53.26.2 (1): Derivations descend through normalization exactly when they fix every exceptional point. -/

/- Lemma 53.26.2 (2): Derivations on the curve lift uniquely to compatible derivations on the normalization. -/

