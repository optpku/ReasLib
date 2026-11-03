/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage.FreePresentation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

variable {S : Scheme.{u}} {X : Over S} {F : X.left.Modules}
  [LocallyOfFiniteType X.hom] [F.IsQuasicoherent] [F.IsFiniteType] {s : S}

/- Lemma 38.4.9 (1): At the generic point of the model fibre, the pushforward
of the auxiliary module admits a finite free map of positive rank whose induced
fibre map is bijective. -/

/- Lemma 38.4.9 (2): Every positive-rank finite free map that is bijective at
the generic fibre point has cokernel of strictly smaller fibrewise support
dimension than the original module. -/

