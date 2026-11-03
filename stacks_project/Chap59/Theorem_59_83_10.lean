/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Torsion
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Etale.CurveCohomology

universe u

/- Theorem 59.83.10. Locally torsion abelian étale sheaves on separated finite-type
schemes of dimension at most one over an algebraically closed field satisfy the eight
vanishing, finiteness, base-change, and open-restriction properties. -/

