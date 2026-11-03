/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Tor.TensorAction
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of the tensor-product cotangent cone

For commutative algebras over a common base, the canonical tensor-product
cotangent cone has zero homology in degrees at least `-1`, and its degree `-2`
homology is the first Tor module with its canonical tensor-product algebra action.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ModuleCat.Tor
open scoped TensorProduct

universe u

namespace Algebra.CotangentComplex

end Algebra.CotangentComplex
