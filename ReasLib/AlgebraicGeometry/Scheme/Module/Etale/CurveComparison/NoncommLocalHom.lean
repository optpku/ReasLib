/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LinearSheafHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ModuleRestrictionIso

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace NoncommLocalHom
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)

/-- Restriction along the specified coefficient map, on the original carriers. -/
abbrev modules := ModuleCat.restrictScalars h

/-- The same coefficient ring maps centrally to the opposite ring. -/
def opScalarHom : A →+* Rᵐᵒᵖ where
  toFun a := MulOpposite.op (h a)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp
  map_mul' := by
    intro a b
    apply MulOpposite.unop_injective
    change h (a * b) = h b * h a
    rw [map_mul, hc]

/-- Centrality is preserved when passing to the opposite ring without changing A. -/
theorem opScalarHom_central (a : A) (r : Rᵐᵒᵖ) :
    opScalarHom h hc a * r = r * opScalarHom h hc a := by
  apply MulOpposite.unop_injective
  exact (hc a r.unop).symm

/-- Left multiplication by r is A-linear after the actual scalar restriction. -/
def scalarModuleEnd (M : ModuleCat.{u + 1} R) (r : R) :
    (modules h).obj M ⟶ (modules h).obj M :=
  -- Local instance justification (defeq pin): this is the A-action used by ModuleCat.restrictScalars h on the same M.
  letI := Module.compHom M h
  ModuleCat.ofHom
    { toFun := fun m ↦ r • (m : M)
      map_add' := by intros; exact smul_add _ _ _
      map_smul' := by
        intro a m
        change r • (h a • m) = h a • (r • m)
        rw [smul_smul, smul_smul, hc] }

/-- The module-level precomposition used on every chart of local Hom. -/
def linearPrecomp (M : ModuleCat.{u + 1} R) (N : ModuleCat.{u + 1} A)
    (r : R) (f : (modules h).obj M ⟶ N) : (modules h).obj M ⟶ N :=
  scalarModuleEnd h hc M r ≫ f

variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (modules h)]

/-- Scalar restriction of sheaves, retaining their sections and restriction functions. -/
abbrev sheaves := sheafCompose Y.smallEtaleTopology (modules h)

variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A))

variable {F J}

end NoncommLocalHom
