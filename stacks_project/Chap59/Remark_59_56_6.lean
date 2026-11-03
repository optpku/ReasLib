/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.FieldTheory.Galois.AlgebraicallyClosed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GeometricPointSections

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Remark 59.56.6: the geometric stalk functor is naturally inverse image along the
geometric point followed by sections over the spectrum of its algebraically closed field. -/

