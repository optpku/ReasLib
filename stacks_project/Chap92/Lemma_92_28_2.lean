/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.FibreProduct.Homology
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent
open AlgebraicGeometry.AlgebraicSpace.Cotangent.FibreProduct

universe u

/- Lemma 92.28.2 (1): The fibre-product cotangent cone has zero homology in degrees
zero and minus one. -/

/- Lemma 92.28.2 (2): At each geometric point of the fibre product, the degree minus
two homology stalk is Tor_1 of the factor local rings over the base local ring,
extended to the fibre-product local ring. -/

