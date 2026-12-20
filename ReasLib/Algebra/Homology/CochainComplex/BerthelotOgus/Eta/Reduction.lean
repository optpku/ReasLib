/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta
public import ReasLib.Algebra.Homology.HomologicalComplex.CanonicalRows
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal
public import ReasLib.RingTheory.Ideal.Principal

/-!
# Reduction of the Berthelot-Ogus eta complex

This file constructs `eta f K` modulo the principal ideal `(f)` for a nonnegative cochain
complex.  The quotient complex is owned by `HomologicalComplex.ModIdeal`; this leaf supplies the
eta-specific operation of dividing a degree-`n` representative by its visible factor `f ^ n`
before reduction.  The resulting map lands canonically in the cycles, and hence in the homology,
of `K` modulo `(f)`.
@stack 0F7S
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Nat
namespace Reduction

variable {A : Type u} [CommRing A]

/-- A representative obtained by dividing an eta-term element by its visible factor `f ^ n`.
The range witness stored in the eta term supplies the representative directly. -/
noncomputable def divide
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) (x : term f K n) : K.X n :=
  Classical.choose (LinearMap.mem_range.mp x.2.1)

end Reduction
end CochainComplex.BerthelotOgus.Nat
