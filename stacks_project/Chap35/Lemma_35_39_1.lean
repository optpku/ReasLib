/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.Representable
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open CategoryTheory.GrothendieckTopology

universe u v

/- Lemma 35.39.1: for a covering family in a chosen big standard site, explicit
representable gluing is an equivalence from slice-object descent data to sheaves whose products
with all covering representables are representable. -/

/- The representing object for each local product is the corresponding local slice object. -/

/- The glued sheaf is representable exactly when its slice descent datum is effective. -/

