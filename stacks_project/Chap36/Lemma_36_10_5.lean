/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TorDimension.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape

noncomputable section

universe u

/- Lemma 36.10.5 (1): the affine tilde object associated to an `A`-module complex has
Tor-amplitude in `[a, b]` over the inverse-image structure sheaf if and only if the complex,
derived-restricted along `R ⟶ A`, has Tor-amplitude in `[a, b]` over `R`. -/

/- Lemma 36.10.5 (2): the affine tilde object associated to an `A`-module complex locally has
finite Tor dimension over the inverse-image structure sheaf if and only if the complex,
derived-restricted along `R ⟶ A`, has finite Tor dimension over `R`. -/

