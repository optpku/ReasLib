/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.ExternalTensor

open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 29.33.2: an order-`k` differential operator on `X/S` extends uniquely to the external
tensor product on `X ×_S Y`, relative to `Y`, and acts on local pure tensors through the given
operator on the first factor. -/

