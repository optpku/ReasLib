/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Quotient.Fpqc
import StacksCheckRecall

/-!
# Remark 99.7.3

Kernel-identified quasi-coherent quotients of a module on an algebraic space are
in bijection with compatible families of such quotients along an fpqc covering.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.QCoh CategoryTheory.Limits

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

/- Remark 99.7.3: restriction gives a bijection between quasi-coherent quotients
and compatible families of quasi-coherent quotients along an fpqc covering,
with agreement tested on the specified fpqc coverings of pairwise fibre products. -/

end AlgebraicGeometry.AlgebraicSpace.QCoh
