/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Atiyah.Triangle
import StacksCheckRecall

universe u

open CategoryTheory

/- Definition 92.17.1: Let A → B be a ring map. Let M be a B-module.
The map M ⟶ (L_{B/A} ⊗^L_B M)⟦1⟧ in 92.17.0.1 is called the Atiyah class of M.
This is Algebra.CotangentComplex.Atiyah.connectingMap, equivalently the third
arrow of Algebra.CotangentComplex.Atiyah.triangle. -/

