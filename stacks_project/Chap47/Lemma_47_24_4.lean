/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

/- The canonical upper-shriek comparison for a flat coefficient extension. -/

/- Lemma 47.24.4: for a finite-type map R → A and a flat map of Noetherian rings
R → R', the canonical upper-shriek base-change morphisms are functorial, and their
components are isomorphisms on bounded-below objects. -/

