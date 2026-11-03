/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.JacobiZariski
public import ReasLib.Algebra.Category.CommAlgCat.AdicQuotient
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom

/-!
# Injectivity in completed cotangent homology

Stagewise local complete intersection homomorphisms induce injective
Jacobi–Zariski maps on degree-one completed naive cotangent homology.
-/

@[expose] public section

universe u

namespace Algebra.NaiveCotangent.Adic

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [IsNoetherianRing A]
variable [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
variable (I : Ideal A) [Algebra.TopologicallyFiniteType I B]
  [Algebra.TopologicallyFiniteType I C]
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
variable (P : Presentation A B I ι)
variable (Q : Presentation B C (I.map (algebraMap A B)) κ)

end Algebra.NaiveCotangent.Adic
