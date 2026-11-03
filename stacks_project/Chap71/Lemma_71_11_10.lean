/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Proper
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj SheafOfModules.RingedSite

universe u

/- Lemma 71.11.10. For a quasicoherent commutative graded algebra sheaf, finite type over
degree zero and over the base are equivalent under the common finite-module condition on
degree zero. Under these conditions its relative projective-spectrum morphism is proper. -/

