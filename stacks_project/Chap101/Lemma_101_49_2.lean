/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Sober
import StacksCheckRecall

/-!
# Sober points of decent locally Noetherian algebraic stacks

The points space of a decent locally Noetherian algebraic stack is sober in the
sense of Topology, Definition 5.8.6, and locally Noetherian.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicStack

universe u

/- Lemma 101.49.2: The points space of a decent locally Noetherian algebraic
stack is sober and locally Noetherian. -/

/- Local Noetherianity also holds without the decency assumption. -/

