/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.HomDiagram
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Limit.QcqsAffine

public section

/-!
# Derived Hom diagrams for qcqs affine limits

This module constructs the direct stage and limiting derived pullbacks, together with
the canonical filtered diagram of their Hom types.
-/

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Limit.QcqsAffineLimit.DerivedHom

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}}
variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

/-- The projection from a stage in the cofinal tail to the distinguished base stage. -/
private noncomputable abbrev stageProjection
    (s : Scheme.Limit.QcqsAffineLimit D)
    (j : (Over (OrderDual.toDual s.base))ᵒᵖ) :
    D.obj j.unop.left ⟶ D.obj (OrderDual.toDual s.base) :=
  D.map j.unop.hom

/-- The transition morphism associated to a morphism in the opposite cofinal tail. -/
private noncomputable abbrev stageTransition
    (s : Scheme.Limit.QcqsAffineLimit D)
    {j k : (Over (OrderDual.toDual s.base))ᵒᵖ} (f : j ⟶ k) :
    D.obj k.unop.left ⟶ D.obj j.unop.left :=
  D.map f.unop.left

/-- The limiting cone projection to the distinguished base stage. -/
private noncomputable abbrev limitProjection
    (s : Scheme.Limit.QcqsAffineLimit D) :
    s.limitCone.cone.pt ⟶ D.obj (OrderDual.toDual s.base) :=
  s.limitCone.cone.π.app (OrderDual.toDual s.base)

end AlgebraicGeometry.Scheme.Limit.QcqsAffineLimit.DerivedHom
