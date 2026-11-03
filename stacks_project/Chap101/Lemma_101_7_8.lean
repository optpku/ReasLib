/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiCompact.Permanence
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiSeparated.Permanence
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open Bicategory
open scoped Bicategory

universe u

/- Lemma 101.7.8 (1): if `X` is quasi-compact and `Y` is quasi-separated, then `f`
is quasi-compact. -/

/- Lemma 101.7.8 (2): if `X` is quasi-compact and quasi-separated and `Y` is
quasi-separated, then `f` is quasi-compact and quasi-separated. -/

/- Lemma 101.7.8 (3): a 2-fibre product of quasi-compact and quasi-separated
algebraic stacks is quasi-compact and quasi-separated. -/

