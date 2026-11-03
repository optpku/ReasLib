/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.NormalCurve.Nagata
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 32.17.2: let `S` be a Nagata scheme and let `f : X ⟶ Y` be a morphism of schemes
locally of finite type over `S`. Then `f` is separated if and only if the Nagata-base
one-dimensional normal-curve valuative uniqueness condition over `S` holds. -/

