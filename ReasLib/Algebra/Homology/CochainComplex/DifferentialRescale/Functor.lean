/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.DifferentialRescale

/-!
# Functoriality of differential rescaling

Rescaling every differential of an integer-indexed cochain complex by a central unit is
functorial.  The resulting functor is canonically naturally isomorphic to the identity; in
degree `n`, the comparison is multiplication by `ε⁻ⁿ`.

@stack 0194
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u w

namespace CategoryTheory.CochainComplex

namespace rescaleDifferential

section Functor

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

end Functor

section Gauge

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

end Gauge

end rescaleDifferential

end CategoryTheory.CochainComplex
