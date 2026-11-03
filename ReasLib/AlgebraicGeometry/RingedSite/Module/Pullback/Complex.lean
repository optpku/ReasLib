/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of complexes of modules on ringed sites

The inverse-image functor of a bundled morphism of ringed sites acts degreewise on homological
complexes.  This is pure functorial data: it is independent of flatness, K-flatness, and any
commutative presentation of the structure sheaves.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

namespace RingedSite.Hom

namespace modulePullbackComplex

end modulePullbackComplex

namespace modulePullbackHomotopy

end modulePullbackHomotopy
end RingedSite.Hom
