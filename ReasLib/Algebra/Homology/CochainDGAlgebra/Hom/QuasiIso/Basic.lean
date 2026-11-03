/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-isomorphisms of Cochain DG Algebras

This leaf owns the morphism property of quasi-isomorphisms of cochain differential graded
algebras. It is independent of derived categories and restriction or extension of scalars.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MorphismProperty

universe u v

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

namespace QuasiIso

end QuasiIso

section Inference

variable (A : CochainDGAlgebra.{u, v} R)

end Inference

end CochainDGAlgebra
