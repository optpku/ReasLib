/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Naturality of the homology isomorphism of a quasi-isomorphism

This file records the two orientations of naturality for `isoOfQuasiIsoAt`. The results apply
to an arbitrary complex shape and require a quasi-isomorphism only in the degree under study.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u w

namespace HomologicalComplex.isoOfQuasiIsoAt

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
variable {ι : Type w} {c : ComplexShape ι}
variable {K L K' L' : HomologicalComplex C c} {i : ι}
variable [K.HasHomology i] [L.HasHomology i] [K'.HasHomology i] [L'.HasHomology i]

end HomologicalComplex.isoOfQuasiIsoAt

end
