/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Etale.Weakly
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibers of ind-etale ring maps

This file owns the canonical map from an ind-etale fiber to the product of its
branch residue fields.  The Noetherian source-facing results are accompanied by
versions that only assume the selected fiber is Noetherian.

@stack 0AH1
-/

@[expose] public section

universe u v

namespace Ideal

variable {A : Type u} [CommRing A]

/-- The canonical map from `p.Fiber B` to the product of the residue fields at
the primes of `B` lying over `p`. -/
@[stacks 0AH1 "canonical map from an ind-etale fiber to branch residue fields"]
noncomputable def fiberToPiResidueField (p : Ideal A) [p.IsPrime]
    (B : Type v) [CommRing B] [Algebra A B] :
    p.Fiber B →+* ∀ q : p.primesOver B, q.1.ResidueField :=
  let φ : ∀ q : p.primesOver B, p.Fiber B →+* q.1.ResidueField :=
    fun q ↦
      (Algebra.TensorProduct.lift
        (Ideal.ResidueField.mapₐ p q.1 (Algebra.ofId _ _) (q.1.over_def p))
        (IsScalarTower.toAlgHom _ _ _)
        (fun _ _ ↦ Commute.all _ _)).toRingHom
  RingHom.pi φ

end Ideal

namespace RingHom.IndEtale

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end RingHom.IndEtale
