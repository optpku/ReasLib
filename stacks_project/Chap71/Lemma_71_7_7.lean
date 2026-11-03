/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.ZeroSection.UniversalProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.ZeroScheme
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 71.7.7 (1) and (2): a morphism pulls the section back to zero exactly when
it factors through the zero scheme. Together with vanishing on the zero-scheme
inclusion checked below, this gives maximality among vanishing closed subspaces. -/

/- Lemma 71.7.7 (1): the section vanishes on the zero scheme itself. -/

/- Lemma 71.7.7 (3): the zero scheme of a section of an invertible sheaf is a locally
principal closed subspace. -/

/- Lemma 71.7.7 (4): the zero scheme is an effective Cartier divisor if and only if the
section is regular. -/

