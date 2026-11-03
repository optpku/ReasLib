/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.Blowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open scoped DirectSum

noncomputable section

universe u

/- Lemma 45.14.3: for a positive pure-codimension smooth center whose conormal `K₀` class
extends from the ambient smooth projective scheme, a specified refined Gysin class admits a
common exceptional Chow class satisfying the exceptional-divisor product and pushforward
relations. -/

