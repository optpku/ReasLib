/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.FiberComparison.Field
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

/- Lemma 40.10.3: after a common field extension, two arrows of a groupoid scheme
over a field spectrum lift to points related by an automorphism over the extended field. -/

