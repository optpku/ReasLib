/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Henselization
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 59.33.3: the henselization of the stalk at s is the filtered colimit
   of sections over elementary etale neighborhoods of (S, s). -/

