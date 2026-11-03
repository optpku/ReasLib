/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality

@[expose] public section

/-!
# Composition of derived internal-Hom objects

Lemma 15.74.4 (0A8J): composition of derived internal-Hom objects is the canonical
closed-monoidal composition transported through an explicit fixed-right derived tensor model.
The reusable owner is `CategoryTheory.DerivedCategory.InternalHom`.

@stack 0A8J
-/

/- Lemma 15.74.4 (0A8J): canonical derived internal-Hom composition and its functoriality. -/

#check @CategoryTheory.DerivedCategory.InternalHom.mapOf

