/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommFiniteCoefficient
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites

/-!
# Transport of scalar restriction isomorphisms

Given a ring homomorphism `h : A →+* B`, `restrictionIso` promotes an additive
equivalence from a `B`-module to an `A`-module to a module isomorphism after
restriction along `h`. The required compatibility says that the equivalence
takes multiplication by `h a` to multiplication by `a`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace NoncommIntrinsicDualTransport

/-- Rebundle a specified additive equivalence with its scalar restriction law.
This keeps nested sheaf/module instance elaboration out of the data map. -/
def restrictionIso {A B : Type*} [Ring A] [Ring B] (h : A →+* B)
    (N : ModuleCat.{u + 1} B) (M : ModuleCat.{u + 1} A) (e : N ≃+ M)
    (he : ∀ (a : A) (x : N), e (h a • x) = a • e x) :
    (ModuleCat.restrictScalars h).obj N ≅ M :=
  -- Local instance justification (defeq pin): this is exactly the source action of restrictScalars h.
  letI := Module.compHom N h
  (show (ModuleCat.restrictScalars h).obj N ≃ₗ[A] M from
    { __ := e
      map_smul' := he }).toModuleIso

variable (R : Type (u + 1)) [Ring R] [Finite R]

variable (Y : Scheme.{u})

variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

end NoncommIntrinsicDualTransport
