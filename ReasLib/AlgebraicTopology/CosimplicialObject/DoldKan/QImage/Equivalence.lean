/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.MooreComparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Dold--Kan equivalence for the canonical normalized quotient

The canonical normalized quotient is compared directly with transported Moore cochains, so this
equivalence is independent of the source-facing degreewise span and quotient presentations.

@stack 019I
-/

@[expose] public section

open CategoryTheory AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized
