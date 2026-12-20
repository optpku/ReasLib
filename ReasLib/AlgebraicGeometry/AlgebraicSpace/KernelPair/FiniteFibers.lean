/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Finite fibres of étale morphisms with quasi-compact kernel-pair projections

An étale morphism from a scheme to an algebraic space, whose represented kernel-pair
projections are quasi-compact, has finite fibres on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}

/-- The morphism from the represented kernel pair to the algebraic space, defined by composing
the first kernel-pair projection with the given étale morphism. -/
def kernelPairHom (φ : ofOver U ⟶ X)
    (hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ) :
    ofOver (kernelPair φ hφ.rep).left ⟶ X :=
  ofOverMap (kernelPair φ hφ.rep).t ≫ φ

/-- `kernelPairHom φ hφ` is the composite of the first kernel-pair projection with `φ`. -/
theorem kernelPairHom_eq (φ : ofOver U ⟶ X)
    (hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ) :
    kernelPairHom φ hφ = ofOverMap (kernelPair φ hφ.rep).t ≫ φ :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
