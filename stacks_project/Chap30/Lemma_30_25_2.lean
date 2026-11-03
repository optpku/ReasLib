/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.Thickening
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open Scheme.IdealSheafData

noncomputable section

universe u

/- Lemma 30.25.2: Let `X` be a Noetherian scheme with ideal sheaves `I` and `K`. If
completion is an equivalence on every positive-power `K`-thickening and a coherent formal
module admits an approximation whose stagewise kernel and cokernel are uniformly annihilated
by a power of `K`, then it lies in the essential image of completion. -/

