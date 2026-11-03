/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange.Comparison
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange.Comparison.ScalarExtension.At
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar-extension facade for canonical `RHom` base change

This file only specializes the generic comparison to the canonical derived extension-of-scalars
functor.  The tensor comparison and the coherent closed comparisons remain explicit inputs: the
facade does not install a local monoidal instance or claim that an arbitrary pointwise family is
natural.

@stack 08I4
@stack 0E1X
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.DerivedCategory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension

variable {R S : Type u} [CommRing R] [CommRing S]

section Comparison

variable [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} R))]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} S))]

namespace FixedRight

end FixedRight

end Comparison

end CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension
