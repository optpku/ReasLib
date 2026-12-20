/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType

/-!
# Finite presentation scheme morphisms

This file packages finite presentation of scheme morphisms from mathlib's local finite-presentation
condition together with quasi-compactness and quasi-separatedness. The pointwise affine API is
kept for arguments that need a chosen source point and affine neighborhoods.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A morphism `f : X ⟶ S` is of finite presentation at `x ∈ X` when `x` has affine source and
target neighborhoods on which the induced ring homomorphism is of finite presentation. -/
def FinitePresentationAt (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
    ∃ V : S.affineOpens,
      ∃ e : U ≤ f ⁻¹ᵁ V,
        (CommRingCat.Hom.hom (f.appLE V U e)).FinitePresentation

/-- A scheme morphism is of finite presentation when it is locally of finite presentation,
quasi-compact, and quasi-separated. -/
class FinitePresentation : Prop extends
    LocallyOfFinitePresentation f,
    QuasiCompact f,
    QuasiSeparated f

/-- Local finite presentation, quasi-compactness, and quasi-separatedness canonically give finite
presentation. -/
instance instFinitePresentation
    [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    FinitePresentation f where
  toLocallyOfFinitePresentation := inferInstance
  toQuasiCompact := inferInstance
  toQuasiSeparated := inferInstance

/-- A morphism of finite presentation is locally of finite presentation. -/
instance instLocallyOfFinitePresentationOfFinitePresentation [h : FinitePresentation f] :
    LocallyOfFinitePresentation f :=
  h.toLocallyOfFinitePresentation

/-- A morphism of finite presentation is quasi-compact. -/
instance instQuasiCompactOfFinitePresentation [h : FinitePresentation f] :
    QuasiCompact f :=
  h.toQuasiCompact

/-- A morphism of finite presentation is quasi-separated. -/
instance instQuasiSeparatedOfFinitePresentation [h : FinitePresentation f] :
    QuasiSeparated f :=
  h.toQuasiSeparated

/-- The image of a locally constructible set under a quasi-compact, locally finitely presented
morphism of schemes is locally constructible. -/
theorem chevalley [LocallyOfFinitePresentation f] [QuasiCompact f]
    {s : Set X} (hs : Topology.IsLocallyConstructible s) :
    Topology.IsLocallyConstructible (f '' s) := by
  exact f.isLocallyConstructible_image hs

end Scheme.Hom
end AlgebraicGeometry
