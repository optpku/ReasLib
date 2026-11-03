/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Basic
import StacksCheckRecall

universe u

/- Definition 92.3.2: The cotangent complex `L_{B/A}` of a ring map `A ⟶ B` is
the complex of `B`-modules associated to the simplicial `B`-module
`Ω_{P_•/A} ⊗_{P_•, ε} B`, where `ε : P_• ⟶ B` is the standard resolution of `B`
over `A`. -/

