/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Group.Differentials
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MonObj
open scoped AlgebraicGeometry

universe u

/- Lemma 39.6.3: Translation invariance identifies the relative differentials of a group
scheme with the pullbacks of its identity-section conormal sheaf and identity-restricted
differentials through canonical comparison morphisms. -/

/- The pulled-back conormal comparison at the identity section is an isomorphism. -/

/- Over the spectrum of a field, the relative differential sheaf of a group scheme is free. -/

