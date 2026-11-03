/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.SpaceComparison
public import stacks_project.Chap96.Lemma_96_14_2_Restriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

noncomputable section

universe u

/- Lemma 96.14.2. Let S be a scheme and let X over (Sch/S)_fppf be a
category fibred in groupoids represented by an algebraic space F. Restriction
of quasi-coherent modules to F_étale is an equivalence, with specified
quasi-inverse π_F^*, compatible with pullback along all morphisms between
such represented categories. -/

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {F G : AlgebraicSpace S} {X Y : GroupoidsOver S}

namespace QCoh

end QCoh

end AlgebraicGeometry.GroupoidsOver
