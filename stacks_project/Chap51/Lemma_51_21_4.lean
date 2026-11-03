/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.Annihilation
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open Scheme.Modules
open AffineBaseModuleDerivedAdjunction
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

/- Lemma 51.21.4: if `t` bounds the number of generators of the center ideal `I`,
then one power of the exceptional ideal annihilates every degree-`j` cohomology sheaf of
`Lp^* M̃`, uniformly for all `A`-modules `M` and all `j ≤ -t`. -/

