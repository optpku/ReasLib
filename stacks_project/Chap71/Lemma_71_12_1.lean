/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Etale

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
open CategoryTheory SheafOfModules.RingedSite

universe u

/- Lemma 71.12.1: A map of quasi-coherent graded algebras on an algebraic space
induces an open domain in the target relative Proj, a morphism to the source
relative Proj over the base, and an integral graded Serre-twist algebra map.
The triple agrees with the scheme construction after every étale scheme base
change and is characterized up to the unique compatible domain isomorphism. -/

