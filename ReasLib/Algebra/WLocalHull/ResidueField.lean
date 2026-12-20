/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.TotallyDisconnected
public import ReasLib.Topology.WLocal
public import ReasLib.RingTheory.RingHom.IndZariski
public import ReasLib.RingTheory.Algebraic.ResidueField
public import ReasLib.Algebra.WLocalHull.AlongClosed

/-!
# Going up along algebraic residue-field extensions of a w-local affine

If `Spec(A)` is w-local and `A → B` induces algebraic residue-field extensions,
the closed-points ideal `I` of `A` remains a closed-points locus after base
change to `B`, and the specializing localization `alongClosed B (I.map _)`
supplies the induced w-local map back to `Spec(A)`.
-/

@[expose] public section

universe u

open PrimeSpectrum

namespace Algebra.WLocalHull

variable {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]
variable (I : Ideal A)

/-- The composite structure map `A → alongClosed B (I.map (algebraMap A B))`
inducing `p : Spec(alongClosed B (I.map (algebraMap A B))) → Spec(A)`. -/
noncomputable def alongClosedComp :
    A →+* alongClosed B (I.map (algebraMap A B)) :=
  (algebraMap B (alongClosed B (I.map (algebraMap A B)))).comp (algebraMap A B)

/-- `alongClosedComp B I` is the composite of `algebraMap A B` with the structure
map of `alongClosed B (I.map (algebraMap A B))`. -/
theorem alongClosedComp_eq :
    alongClosedComp B I =
      (algebraMap B (alongClosed B (I.map (algebraMap A B)))).comp
        (algebraMap A B) :=
  rfl

variable [WLocalSpace (PrimeSpectrum A)]

end Algebra.WLocalHull
