/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.EtaleProjectiveCover

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 38.12.7: a finitely presented scheme morphism flat at every point of a fibre
admits an affine elementary étale base neighbourhood and an affine étale source cover
of that fibre whose global sections are projective over those of the refined base. -/

