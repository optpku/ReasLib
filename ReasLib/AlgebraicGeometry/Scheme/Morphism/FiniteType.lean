/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType

/-!
# Finite type scheme morphisms

This file relates the pointwise affine-neighborhood formulation of finite type to local finite
type and packages finite type as local finite type together with quasi-compactness.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A morphism `f : X ⟶ S` is of finite type at `x` if there are affine source and target
neighborhoods on which the induced ring homomorphism is of finite type. -/
def FiniteTypeAt (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
    ∃ V : S.affineOpens,
      ∃ e : U ≤ f ⁻¹ᵁ V,
        (CommRingCat.Hom.hom (f.appLE V U e)).FiniteType

/-- A scheme morphism is of finite type if it is quasi-compact and locally of finite type. -/
class FiniteType : Prop extends QuasiCompact f, LocallyOfFiniteType f

/-- A quasi-compact morphism that is locally of finite type is of finite type. -/
instance instFiniteType [QuasiCompact f] [LocallyOfFiniteType f] : FiniteType f where
  toQuasiCompact := inferInstance
  toLocallyOfFiniteType := inferInstance

/-- A finite type morphism is quasi-compact. -/
instance instQuasiCompactOfFiniteType [h : FiniteType f] :
    QuasiCompact f :=
  h.toQuasiCompact

/-- A finite type morphism is locally of finite type. -/
instance instLocallyOfFiniteTypeOfFiniteType [h : FiniteType f] :
    LocallyOfFiniteType f :=
  h.toLocallyOfFiniteType

/-- Finite type structures are proposition-valued. -/
instance instSubsingletonFiniteType :
    Subsingleton (FiniteType f) :=
  inferInstance

end Scheme.Hom
end AlgebraicGeometry
