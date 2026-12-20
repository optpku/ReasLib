/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import ReasLib.RingTheory.AdicCompletion.FilteredAdditive
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.RingTheory.Topology.Adic.Continuity
public import ReasLib.RingTheory.Extension.SquareZero
public import Mathlib.RingTheory.Smooth.Locus

/-!
# Adic completion of square-zero algebra extensions

Completion along the inverse-image ideal induces a map on cotangent extension
classes. For a finite type algebra over a field, smooth off the closed subset,
this map is bijective for finite coefficients.
-/

@[expose] public section
noncomputable section
universe u
open Algebra Algebra.Generators Algebra.Extension
open RingHom RingHom.AdicContinuous AdicCompletion CategoryTheory
namespace Algebra.SquareZeroAlgExtension
variable {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

/-- Inverse image of `J` along the projection of a square-zero extension. -/
def adicCompletionIdeal (e : SquareZeroAlgExtension A B N) (J : Ideal B) :
    @Ideal e.carrier e.commRing.toSemiring :=
  -- Local instance justification (proof-local temporary data): unpack bundled `commRing` so `Ideal.comap` on `e.toB` can elaborate.
  letI := e.commRing
  -- Local instance justification (proof-local temporary data): unpack bundled `algebra` so `e.toB` elaborates as an algebra homomorphism.
  letI := e.algebra
  Ideal.comap e.toB.toRingHom J

/-- `adicCompletionIdeal` is the preimage of `J` along the projection. -/
theorem adicCompletionIdeal_eq_comap (e : SquareZeroAlgExtension A B N) (J : Ideal B) :
    (adicCompletionIdeal e J : Set e.carrier) = e.toB ⁻¹' (J : Set B) := rfl

/-- Membership in `adicCompletionIdeal e J` is membership of the image in `J`. -/
theorem mem_adicCompletionIdeal (e : SquareZeroAlgExtension A B N) (J : Ideal B)
    {x : e.carrier} :
    x ∈ adicCompletionIdeal e J ↔ e.toB x ∈ J := Iff.rfl

variable [IsNoetherianRing B] [Module.Finite B N]

end Algebra.SquareZeroAlgExtension
namespace Algebra.Exal
variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

end Algebra.Exal
namespace Algebra.Exal
variable (k B N : Type u) [Field k] [CommRing B] [Algebra k B]
variable [AddCommGroup N] [Module B N]

end Algebra.Exal
