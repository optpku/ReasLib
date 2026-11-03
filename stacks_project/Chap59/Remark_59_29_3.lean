/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.EtaleNeighborhood.Correspondence
import StacksCheckRecall

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.GeometricPoint.EtaleNeighborhood

universe u

/- Remark 59.29.3 (1): an étale neighbourhood of a geometric point of `S` determines an
étale neighbourhood of the ordinary point over which it lies, by taking the unique point
of the neighbourhood scheme under the geometric lift. -/

/- Remark 59.29.3 (2): given an étale neighbourhood of the ordinary image of a geometric
point, the residue-field extension is finite separable, so there is a geometric étale
neighbourhood of the geometric point on the same underlying étale scheme. -/

