/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.PurelyInseparable
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

universe u

/- Lemma 53.13.2: a nonconstant morphism of proper nonsingular curves whose induced
function-field extension is purely inseparable factors as a finite chain of morphisms of
degree equal to the positive characteristic, with every intermediate function-field
extension inseparable. -/

