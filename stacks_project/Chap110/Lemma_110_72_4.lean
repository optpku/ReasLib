/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.HomStack.NonEffective
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.GroupoidsOver AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.HomStack
open scoped CategoryTheory.MonObj

universe u

/- Lemma 110.72.4: the canonical restriction from the mapping-stack fibre over
the power-series spectrum to compatible formal objects over its infinitesimal
truncations is not essentially surjective. -/

