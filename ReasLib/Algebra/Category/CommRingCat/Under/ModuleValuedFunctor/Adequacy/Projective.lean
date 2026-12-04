/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Extension
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction

/-!
# Projectivity and finite free kernel presentations

This module re-exports categorical projectivity and the short exact sequence
infrastructure alongside linear adequacy and restriction to finitely presented
algebras. Projectivity asks for lifts across epimorphisms, while linear adequacy
specifies a kernel presentation by a map between finite free modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorLinearlyAdequate

end ModuleValuedFunctor.TensorLinearlyAdequate
