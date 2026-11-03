/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace.Decomposition
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateAcyclic
public import ReasLib.Algebra.Homology.HomologicalComplex.CokernelAcyclic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homological consequences of the source-signed lower-face decomposition

This leaf keeps the 019C consequences downstream of the concrete 019A decomposition.  The
normalized inclusion is a split inclusion whose complementary degenerate complex is acyclic.

@stack 019C
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

universe v u

namespace AlgebraicTopology.normalizedMooreComplex.lowerFace.inclusion

variable {A : Type u} [Category.{v} A] [Abelian A]

end AlgebraicTopology.normalizedMooreComplex.lowerFace.inclusion
