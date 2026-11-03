/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.GroupRepresentation.Tangent
public import ReasLib.RepresentationTheory.Homological.GroupCohomology.Ext
public import ReasLib.RepresentationTheory.Homological.GroupCohomology.FiniteDimensional
import StacksCheckRecall

/-! # Tangent space and infinitesimal automorphisms of a group representation -/

@[expose] public section

open CategoryTheory Functor

universe u

variable (Γ Λ k : Type u) [Group Γ] [CommRing Λ] [IsNoetherianRing Λ] [Field k]
  [Algebra Λ k] [Module.Finite Λ k]
variable {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
variable (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)

/- Lemma 93.5.3
For a finite-dimensional representation, the tangent space is linearly equivalent to
self-Ext and first cohomology with endomorphism coefficients. Infinitesimal automorphisms
are linearly equivalent to degree-zero cohomology and form a finite-dimensional space.
The tangent space is finite-dimensional when the group is finitely generated. The tangent
comparison sends every extension-induced deformation to its canonical extension class. -/

variable [Group.FG Γ]

