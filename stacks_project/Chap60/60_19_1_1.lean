/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicTopology.CosimplicialObject.VertexModule
import StacksCheckRecall

open CategoryTheory Opposite
open scoped Simplicial

universe u

/- 60.19.1.1: `hom` evaluates to the prescribed cutoff formula, and checking
all coordinates gives the displayed naturality equation for the free vertex
modules. -/

