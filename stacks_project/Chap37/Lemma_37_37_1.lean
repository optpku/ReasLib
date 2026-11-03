/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.GeometricallyUnibranch

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.37.1: a locally finite type morphism to an integral scheme that is
geometrically unibranch at the image of `x` is etale at `x` if it is unramified
there and a generization of `x` maps to the generic point. -/

