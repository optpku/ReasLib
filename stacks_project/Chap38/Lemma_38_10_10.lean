/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Stalk
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 38.10.10: if a locally finite-type scheme morphism `f : X ⟶ S` is flat at
`x : X`, then its canonical stalk map is essentially of finite presentation. -/

