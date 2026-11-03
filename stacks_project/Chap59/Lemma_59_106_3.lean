/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.H.EssentialImage
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.Derived
open CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

universe u

/- Lemma 59.106.3: for a bounded-below derived object `K` on the fppf site over
`S`, membership in the essential image of `Rε_*` is equivalent to the
Mayer–Vietoris condition on every square in one of the two canonical
almost-blowup families. -/

