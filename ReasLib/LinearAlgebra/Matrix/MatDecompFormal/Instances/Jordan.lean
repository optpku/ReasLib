/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.ElementaryFactors
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Generalized
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.GeneralizedCompanion
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.GeneralizedExistence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.LowDim
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.SplitSpecialization

/-!
# Jordan Form

These modules develop Jordan blocks, generalized companion blocks, and
similarity to Jordan form over a splitting field.
-/
