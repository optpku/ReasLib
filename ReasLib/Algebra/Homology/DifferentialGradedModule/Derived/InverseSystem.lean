/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Pro.Sequential
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiberwise derived modules on inverse systems of differential graded algebras

For `A : SequentialInverseSystem (CochainDGAlgebra R)`, a derived module system has one derived
right `A n`-module at each stage and a transition after derived extension of scalars.  The
quasi-coherent systems are those whose transition comparisons are isomorphisms.

This auxiliary category localizes each stage before assembling the transitions.  It is useful for
stagewise calculations but is not the global localization `D(ℕ, A)` and does not own the source
notation `QC(A)` outside the explicit `Fiberwise` namespace.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Opposite

namespace DifferentialGradedModule.Derived.Fiberwise

variable {R : Type u} [CommRing R]

namespace System

namespace Hom

end Hom

end System

end DifferentialGradedModule.Derived.Fiberwise
