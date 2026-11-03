/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Presentation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Size
import StacksCheckRecall

/-!
# Remark 87.11.5

On a fixed size-closed big fppf site, the presentation condition is equivalent
to being a coequalizer of representables. Directed affine thickening colimits
with represented stage coproducts satisfy it, in particular countable systems.
An affine-scheme étale atlas gives an algebraic space, and a countable étale
atlas by affine formal algebraic spaces with quasi-compact diagonal gives the
presentation condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

/- Remark 87.11.5: the fixed-site size condition is a locally surjective
representable presentation of a sheaf and its covering kernel pair,
equivalently a coequalizer of two maps between representable sheaves. -/

