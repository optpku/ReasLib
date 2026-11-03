/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Vanishing
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf

universe u

/- Theorem 59.83.11. Locally torsion abelian étale sheaves on finite-type schemes of
dimension at most one over an algebraically closed field have zero cohomology in degrees
at least three, and affine schemes also have zero degree-two cohomology. -/

