/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCoinvariants
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CharacterHomologyEvaluation
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Tensoring finite quotients with the trivial representation

An open invariant submodule of a compact representation gives a finite quotient
with a descended group action. Inclusion of open invariant submodules gives the
transition maps between these quotients.

For each quotient, the tensor product with the trivial right representation is
presented by imposing the relations `a ⊗ g x = a ⊗ x` in the tensor product over
the coefficient ring. The canonical projection sends an element of the compact
representation to the class of one tensored with its image in the quotient.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Finite continuous quotient indices: actual open invariant submodules. -/
structure OpenInvariantSubmodule (M : Cat Λ G) where
  submodule : Submodule Λ M.obj.V.toModule
  isOpen : IsOpen (submodule : Set M.obj.V.toModule)
  stable : ∀ g : G, submodule ≤ submodule.comap (CompactModule.linear Λ (M.obj.ρ g).asHom)

namespace OpenInvariantSubmodule

variable {Λ G} {M : Cat Λ G}

instance : Preorder (OpenInvariantSubmodule Λ G M) where
  le U V := U.submodule ≤ V.submodule
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

def quotient (U : OpenInvariantSubmodule Λ G M) := M.obj.V.toModule ⧸ U.submodule

instance (U : OpenInvariantSubmodule Λ G M) : AddCommGroup (quotient U) :=
  inferInstanceAs (AddCommGroup (M.obj.V.toModule ⧸ U.submodule))
instance (U : OpenInvariantSubmodule Λ G M) : Module Λ (quotient U) :=
  inferInstanceAs (Module Λ (M.obj.V.toModule ⧸ U.submodule))

/-- The actual descended group action on the finite coefficient quotient. -/
def action (U : OpenInvariantSubmodule Λ G M) (g : G) : quotient U →ₗ[Λ] quotient U :=
  U.submodule.mapQ U.submodule (CompactModule.linear Λ (M.obj.ρ g).asHom) (U.stable g)

def quotientMap {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V) :
    quotient U →ₗ[Λ] quotient V :=
  U.submodule.mapQ V.submodule LinearMap.id h

/-- Group-basis balancing for the RIGHT trivial module Λ and LEFT finite
quotient M/U. This is the explicit relative tensor presentation over Λ[G];
the continuous finite action factors through a finite group quotient. -/
def tensorRelations (U : OpenInvariantSubmodule Λ G M) :
    Submodule Λ (Λ ⊗[Λ] quotient U) :=
  Submodule.span Λ (Set.range (fun gax : G × Λ × quotient U ↦
    gax.2.1 ⊗ₜ[Λ] action U gax.1 gax.2.2 - gax.2.1 ⊗ₜ[Λ] gax.2.2))

def tensorCarrier (U : OpenInvariantSubmodule Λ G M) :=
  (Λ ⊗[Λ] quotient U) ⧸ tensorRelations U

instance (U : OpenInvariantSubmodule Λ G M) : AddCommGroup (tensorCarrier U) :=
  inferInstanceAs (AddCommGroup ((Λ ⊗[Λ] quotient U) ⧸ tensorRelations U))
instance (U : OpenInvariantSubmodule Λ G M) : Module Λ (tensorCarrier U) :=
  inferInstanceAs (Module Λ ((Λ ⊗[Λ] quotient U) ⧸ tensorRelations U))

/-- Projection m ↦ [1 ⊗ (m mod U)], before taking compact coinvariants. -/
def projection (U : OpenInvariantSubmodule Λ G M) : M.obj.V.toModule →ₗ[Λ] tensorCarrier U :=
  (tensorRelations U).mkQ.comp
    ((TensorProduct.mk Λ Λ (quotient U) 1).comp U.submodule.mkQ)

end OpenInvariantSubmodule

end CompactRepresentation
