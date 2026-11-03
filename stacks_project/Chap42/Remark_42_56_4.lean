/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernClass

@[expose] public section

open CategoryTheory

universe u

/- Remark 42.56.4: Total Chern classes give the canonical map from
vector-bundle `K₀` to the completed product of nonnegative Chow-cohomology degrees. -/

/- On a vector-bundle generator, the map is the whole family of Chern-class components. -/

/- Addition in vector-bundle `K₀` is sent to convolution
multiplication of completed total Chern classes. -/

/- A negative generator is sent to the formal inverse of
its total Chern class. -/

