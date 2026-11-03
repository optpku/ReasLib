/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.BivariantClass.Restriction

open CategoryTheory AlgebraicGeometry

universe u

/- Definition 42.33.1: A degree-`p` bivariant class for `f : X ⟶ Y` assigns an
additive cap map on every locally finite-type cartesian base change, compatible
with proper pushforward, flat pullback of fixed relative dimension, and
effective-Cartier Gysin pullback. The collection denoted `A^p(X ⟶ Y)` is
represented by `AlgebraicGeometry.BivariantClass`.
-/

