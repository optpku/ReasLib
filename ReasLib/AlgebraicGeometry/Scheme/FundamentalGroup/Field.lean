/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Fiber
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme
variable (K : Type u) [Field K]

/-- The separably closed point of the spectrum of a field obtained from its
actual separable closure and structure algebra map. -/
def separableClosurePoint : Spec (.of (SeparableClosure K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))

/-- Forget finiteness of a finite étale scheme, retaining its actual étale map. -/
def finiteEtaleAsEtale {X : Scheme.{u}} (V : FiniteEtale X) : X.Etale :=
  { left := V.left, right := V.right, hom := V.hom, prop := V.prop.2 }

end AlgebraicGeometry.Scheme
