/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.NegativeExt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.HomFunctor

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open scoped DerivedExt

noncomputable section

universe u

/- Lemma 99.16.1 (1): Field-valued point characterization of the negative Ext vanishing open. -/

/- Lemma 99.16.1 (2): Negative Ext vanishes after every base change factoring through the open. -/

/- Lemma 99.16.1 (3): The derived Hom presheaf on all algebraic spaces over the open is an fppf sheaf. -/

/- Lemma 99.16.1 (4): The full derived Hom presheaf is represented by an affine, finitely presented algebraic space. -/

