/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange.BoundedBelow
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

/- Lemma 20.17.1 (02N7): for a commutative square of ringed spaces whose horizontal maps
`g : S' ⟶ S` and `g' : X' ⟶ X` are both flat, every `K : D⁺(X.Modules)` has the canonical
base-change map `g^* Rf_* K ⟶ R(f')_* (g')^* K` in `D⁺(S'.Modules)`. -/

