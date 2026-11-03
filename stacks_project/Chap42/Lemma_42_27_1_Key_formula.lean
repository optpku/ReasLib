/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.KeyFormula
import StacksCheckRecall

@[expose] public section

open CategoryTheory Function Set Topology
open AlgebraicGeometry

noncomputable section

universe u v

/- Lemma 42.27.1 (Key formula): the locally finite sum of the two order-weighted divisors of
the chosen generators equals the boundary of their tame symbols. -/

