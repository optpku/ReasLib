/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.SeparationDiagram
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 78.29.1: for a groupoid in algebraic spaces, the canonical stabilizer diagram
commutes, its two left horizontal maps are isomorphisms, and its right square is a
fibre product square. -/

