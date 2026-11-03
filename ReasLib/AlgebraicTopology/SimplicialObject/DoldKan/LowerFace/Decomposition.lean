/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace.Signed
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.Splitting.LowerFace
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Map
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import ReasLib.CategoryTheory.Limits.BinaryBiproduct.Functor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source-signed normalized--degenerate decomposition

This leaf owns the Stacks convention for the normalized Moore summand: the intersection of the
lower-face kernels with differential `(-1)^n d_n`.  The alternating-face complex is the ambient
complex, and the degreewise degenerate complex is its complementary summand.  The older Mathlib
`d₀` decomposition remains in `DoldKan.DegenerateDecomposition` as a convention-specific companion.

@stack 019A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.normalizedMooreComplex.lowerFace

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace projection

end projection

namespace projection

end projection

namespace degenerate

namespace projection

end projection

namespace projection

end projection

end degenerate

namespace decomposition

/- The following coordinate formulas are kept next to the concrete maps.  They are the stable
   rewriting interface for downstream proofs; users should not unfold the biproduct construction. -/

namespace degenerate.ι

end degenerate.ι

namespace inclusion

end inclusion

namespace degenerate.ι

end degenerate.ι

end decomposition

namespace inclusion

end inclusion

namespace projection

end projection

namespace degenerate.projection

end degenerate.projection

namespace degenerate.ι

end degenerate.ι

namespace decomposition

end decomposition

namespace inclusion

end inclusion

namespace degenerate.ι

end degenerate.ι

namespace projection

end projection

namespace degenerate.projection

end degenerate.projection

end AlgebraicTopology.normalizedMooreComplex.lowerFace
