/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogPole.Vanishing
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.DeRham

noncomputable section

universe u

/- Lemma 50.15.6: the first de Rham Chern class of the positive divisor line cups to zero
with every class whose restriction to the divisor vanishes. -/

