/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale.Lifting
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.8.2: a formally étale morphism admits exactly one lift through every
first-order thickening, without any affineness assumptions on the thickened schemes. -/

/- Formal étaleness is equivalently characterized by unique lifting through arbitrary
first-order thickenings. -/

