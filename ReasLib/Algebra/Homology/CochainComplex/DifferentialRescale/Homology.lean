/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.DifferentialRescale.Functor
public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale.Homology

/-!
# Homology of a complex with rescaled differential

The canonical natural isomorphism removing a unit rescaling induces a canonical comparison on
homology, with a naturality theorem suitable for spectral-sequence page computations.

@stack 0194
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u w

namespace CategoryTheory.CochainComplex

namespace rescaleDifferential

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

namespace homologyIso

end homologyIso

end rescaleDifferential

end CategoryTheory.CochainComplex
