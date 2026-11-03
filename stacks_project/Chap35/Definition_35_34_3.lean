/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.DescentData
import StacksCheckRecall

open CategoryTheory

universe u v

/-
Definition 35.34.3: For a family of scheme morphisms `f i : X i ⟶ S`, descent data consist of
schemes over the `X i`, pairwise pullback isomorphisms satisfying the triple-overlap cocycle,
with morphisms given by compatible componentwise maps.
-/

