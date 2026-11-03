/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Limits
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.ObjectProperty.Orthogonal.Retract

/-!
# Homological Detection Windows in Derived Categories of DG Algebras

This leaf records finite windows of homological degrees which detect maps out of a derived object.
The definitions are representation-free: targets range over the intrinsic derived category and
homology is computed by the descended homology functors.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.Derived

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, w} R)

namespace HomologyDetection

end HomologyDetection

namespace FiniteHomologyWindow

end FiniteHomologyWindow

section

variable (S : Set ℤ)

end

end DifferentialGradedModule.Derived
