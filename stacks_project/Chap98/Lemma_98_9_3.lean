/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Lifting
import StacksCheckRecall

/-!
# Lifting formal objects along morphisms formally smooth on objects
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Bicategory

universe u

/- Lemma 98.9.3: a morphism of categories fibred in groupoids over a locally
Noetherian scheme that is formally smooth on objects lifts a formal object
from a specified residue-field lift, over the same Noetherian complete local
ring and structure morphism. The natural isomorphism is vertical at every
truncation. Lean stage zero is source stage one, the residue-field stage. -/

-- The lift can preserve the specified first-stage object and image isomorphism.

