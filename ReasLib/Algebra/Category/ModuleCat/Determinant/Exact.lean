/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Determinant.Prod
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of short exact sequences in `ModuleCat`

A splitting identifies the middle term with the concrete product of the two endpoints via the
shared `ShortComplex.Splitting.prodIso`.  The determinant comparison morphism is therefore
explicit: first apply the determinant product morphism, then transport the resulting determinant
along this product-to-middle isomorphism.  For a short exact sequence with projective target,
Mathlib's projective splitting supplies the splitting data.
@stack 0FJB
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct Module.Determinant

universe u v

namespace ModuleCat.Determinant

variable (R : Type u) [CommRing R]
variable {S : ShortComplex (ModuleCat.{v} R)}

end ModuleCat.Determinant
