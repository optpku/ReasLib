/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Category.ModuleCat.Ext.IdealPower.DerivedBaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.FlatBaseChange.Hom

open CategoryTheory

universe u

/- Lemma 47.9.8: flat base change inducing an isomorphism modulo a finitely
generated ideal gives bijections on every shifted Hom out of a complex with
ideal-power-torsion cohomology. -/

/- The module-level consequence identifies the canonical flat base-change map
on Ext in every degree when the source module is ideal-power torsion. -/

