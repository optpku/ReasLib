/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall

public import stacks_project.Chap42.Lemma_42_59_5
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Commutation

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom.VirtualNormalBundle Gysin

/- Lemma 42.59.7: every bivariant class commutes with the restricted Gysin class of a
local complete intersection morphism admitting an immersion–smooth factorization.
This is expressed coefficientwise in every integer degree, allowing varying normal ranks
and smooth relative dimensions. Regularity, the normal-sheaf bidual identification and a
deformation realization are asserted to exist; the assembled factorization coefficients
represent the Gysin class independently of that realization. The canonical common pullback
in `Commute` accounts for the left cartesian square. -/

end AlgebraicGeometry.BivariantClass
