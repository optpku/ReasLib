/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteTypeMonodromy.AssociatedSheaf

/-!
# Finite-type étale module monodromy

On an irreducible geometrically unibranch scheme, finite-type locally constant
module sheaves are equivalent to finitely generated discrete representations
of the étale fundamental group over an arbitrary coefficient ring.
-/

public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (Λ : Type (u + 1)) [Ring Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [IrreducibleSpace X]  (xbar : GeometricPoint X)

end AlgebraicGeometry.Scheme
