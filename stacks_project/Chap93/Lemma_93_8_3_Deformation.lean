/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.DualNumber

/-!
# Trivial dual-number lift of an algebra deformation

The residue slice projection and the canonical trivial dual-number deformation.
-/

public section

open CategoryTheory Functor ArtinianLocalAlgCat

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

#check (FlatAlgebraCat.dualNumberRingHom Λ k :
  ∀ (P : Type u) [CommRing P] [Algebra k P], (dualNumber Λ k).carrier →+* DualNumber P)

