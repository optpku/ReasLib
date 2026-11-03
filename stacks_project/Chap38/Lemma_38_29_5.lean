/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.OpenSections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

/- Lemma 38.29.5: for a formal-completion system and every quasi-compact open
`U ⊆ X`, derived sections of the coherator homotopy limit on `U`, after
derived extension of scalars to the stage ring, are isomorphic to derived
sections of the stage object on `p n ⁻¹ᵁ U`. -/

