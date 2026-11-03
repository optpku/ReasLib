/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.Locality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 28.8.3: a scheme is Cohen-Macaulay exactly when the section ring of
every affine open is Cohen-Macaulay. -/

variable (X : Scheme.{u})

/- The affine-cover criterion for Cohen-Macaulay schemes. -/

/- The open-cover criterion for Cohen-Macaulay schemes. -/

/- Cohen-Macaulayness restricts to every open subscheme. -/

