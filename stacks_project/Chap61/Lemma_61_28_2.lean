/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.LisseStratification
import StacksCheckRecall

/-!
# Lemma 61.28.2

On a Noetherian scheme, a constructible `Λ`-sheaf on the pro-étale site
admits a finite locally closed partition on which it is lisse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

noncomputable section

universe u w

open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ProEt

/- Lemma 61.28.2: a constructible sheaf on a Noetherian scheme admits a finite
locally closed partition on which its restriction is lisse. -/

