/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard
import StacksCheckRecall

universe u v

/- Remark 34.11.1: restricting any chosen big fppf site to a standard scheme
precoverage gives a chosen site on the same presentation. -/

#check
  (AlgebraicGeometry.Scheme.zariskiTopology :
    CategoryTheory.GrothendieckTopology AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.Scheme.etaleTopology :
    CategoryTheory.GrothendieckTopology AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.Scheme.fppfTopology :
    CategoryTheory.GrothendieckTopology AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.Scheme.bigSmoothSite :
    CategoryTheory.GrothendieckTopology AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.Scheme.bigSyntomicSite :
    CategoryTheory.GrothendieckTopology AlgebraicGeometry.Scheme.{u})
