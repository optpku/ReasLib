/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveLineFiber
import StacksCheckRecall

universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry

/- Lemma 43.22.2: proper intersection with a closed immersion commutes with taking the zero fiber of a dominant family over the projective line and pushing it forward to X. -/

