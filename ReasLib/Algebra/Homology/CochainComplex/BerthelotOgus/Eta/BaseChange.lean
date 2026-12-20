/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.RingTheory.Flat.TorsionFree
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta

/-!
# Flat base change for the Berthelot-Ogus eta operator

Flat scalar extension preserves regular scalar actions degreewise.  Consequently it preserves the
termwise torsion-freeness needed by the eta construction, and the eta operator commutes with flat
base change on nonnegative cochain complexes.
@stack 0GSR
-/

@[expose] public section

open CategoryTheory
open scoped BerthelotOgus nonZeroDivisors

universe u v w

namespace Module.Flat

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Module.Flat

namespace CochainComplex.BerthelotOgus.Nat

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

namespace BaseChange

/-- The ambient degree map from the scalar extension of an eta term to the scalar extension of
the original term.  It is scalar extension of the defining subtype inclusion. -/
noncomputable def inclusionLinear
    (f : A) (K : CochainComplex (ModuleCat.{max v w} A) ℕ) (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj
        (ModuleCat.of A (term f K n)) →ₗ[B]
      (ModuleCat.extendScalars (algebraMap A B)).obj (K.X n) :=
  ((ModuleCat.extendScalars (algebraMap A B)).map
    (ModuleCat.ofHom (term f K n).subtype)).hom

end BaseChange

end CochainComplex.BerthelotOgus.Nat
