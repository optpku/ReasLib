/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Injectives
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.TensorExtension
public import ReasLib.Algebra.Category.ModuleCat.Pure

/-!
# Pure injectivity and restricted module-valued functors

This module re-exports the language of pure injectivity, injective objects,
and restriction to finitely presented algebras. A module is pure injective
when taking Hom into it sends universally exact short complexes to short
exact complexes with the arrows reversed.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor.TensorAdeq

end ModuleValuedFunctor.TensorAdeq
