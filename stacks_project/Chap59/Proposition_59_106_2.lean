/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.H.EssentialImage
import StacksCheckRecall

open CategoryTheory hiding Square
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.Derived
open CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

universe u

/- Proposition 59.106.2: for a bounded-below derived object on the fppf site over
`S`, membership in the essential image of the h-to-fppf right-derived direct
image is equivalent to the Mayer–Vietoris condition on every affine almost
blowup square. -/

