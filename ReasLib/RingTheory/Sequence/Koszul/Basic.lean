/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.ExteriorPower.LeftTensor

/-!
# Koszul complexes of linear forms

This file owns the Koszul chain complex attached to a linear form on an arbitrary module.  The
finite-family presentation and regularity predicates live in separate leaves.

@stack 0622
@stack 0626
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory ExteriorAlgebra exteriorPower

variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]

namespace CliffordAlgebra

end CliffordAlgebra

/-- Left exterior multiplication by `e` on homogeneous exterior powers. -/
@[stacks 0622 "left exterior multiplication in the Koszul complex"]
noncomputable abbrev koszulLeftWedge (e : E) (n : ℕ) :
    ⋀[R]^n E →ₗ[R] ⋀[R]^(n + 1) E :=
  exteriorPower.leftWedge e n

namespace KoszulComplex

/-- Left exterior multiplication as a morphism between the actual terms of the Koszul complex. -/
@[stacks 0626 "left-wedge morphism on Koszul-complex terms"]
noncomputable def leftWedge (e : E) (n : ℕ) :
    (ModuleCat.of R E).exteriorPower n ⟶ (ModuleCat.of R E).exteriorPower (n + 1) :=
  ModuleCat.ofHom (koszulLeftWedge e n)

end KoszulComplex

namespace KoszulDifferential

end KoszulDifferential

/-- The linear form on `E × R` given by `φ` on `E` and multiplication by `a` on `R`. -/
@[stacks 0622 "linear form after adjoining one Koszul element"]
noncomputable abbrev koszulCoprodScalarLinearMap (φ : E →ₗ[R] R) (a : R) :
    E × R →ₗ[R] R :=
  φ.coprod ((LinearMap.id : R →ₗ[R] R).smulRight a)

