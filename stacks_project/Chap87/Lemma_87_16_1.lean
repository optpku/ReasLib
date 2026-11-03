/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.ReductionSeparation
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite
open AlgebraicGeometry.IsFormalAlgebraicSpace

universe u v

/- Lemma 87.16.1: The reduction of a formal algebraic space is a quasi-separated
algebraic space if and only if fibre products of arbitrary morphisms from
quasi-compact schemes are quasi-compact, equivalently if the same holds for
affine schemes. -/

