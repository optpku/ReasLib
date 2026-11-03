/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Morphism
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleRestriction ZeroObject

noncomputable section

universe u

/- Lemma 38.41.4: a morphism between perfect scheme modules of Tor dimension at most one
which both vanish on a scheme-theoretically dense open `U` has, after one `U`-admissible
blowup, perfect kernel, image, and cokernel, each of Tor dimension at most one. -/

