/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalPolynomialSystem
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry.Scheme.Hom.FiniteType

noncomputable section

namespace UniversalPolynomialSystem

#check MultiIndex

#check MultiIndex.toFinsupp

#check CoefficientRing
#check PolynomialRing
#check equation
#check relationIdeal
#check CoordinateRing
#check baseScheme
#check familyScheme
#check projection

/- Example 49.10.5 -/

end UniversalPolynomialSystem
