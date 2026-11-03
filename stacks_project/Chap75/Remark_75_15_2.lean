/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Extension.Support.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Remark 75.15.2: the supported retract extension of Lemma 75.15.1 can be chosen
so that the retract inclusion `P ⟶ R|_W` induces cohomology-sheaf isomorphisms
in every degree strictly above any prescribed cutoff. The initial extension also
admits a finite positive-shift decomposition with nonnegative multiplicities,
as recorded by the companion check below. -/

/- The finite positive-shift decomposition of the initial supported extension. -/

