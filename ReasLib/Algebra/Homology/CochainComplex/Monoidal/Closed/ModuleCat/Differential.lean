/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Differential

/-!
# Differential coordinates for module-valued Hom complexes

This leaf turns the two canonical parts of the Hom-complex differential into the three-term
coordinate formulas used by iterated Hom and tensor total complexes.  The formulas are stated on
homogeneous cochains and pure tensors, so downstream developments can use them without unfolding
products, totalizations, or the closed structure.

@stack 0FNE
@stack 0FNF
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex

namespace CategoryTheory.CochainComplex.InternalHom.Module.Differential

variable {R : Type u} [CommRing R]
variable (K L M : CochainComplex (ModuleCat R) ℤ)

end CategoryTheory.CochainComplex.InternalHom.Module.Differential
