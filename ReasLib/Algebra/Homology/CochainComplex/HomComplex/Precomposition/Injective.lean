/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Precomposition

/-!
# Injective Targets for Hom-Complex Precomposition

This leaf records the exactness properties of contravariant Hom-complex
precomposition against a termwise injective cochain complex.  It is independent
of any particular resolution construction.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.CochainComplex
