/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth covering families of schemes

This leaf defines smooth covering families through the canonical smooth
precoverage and retains the pointwise form needed by geometric arguments.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {ι : Type v}

/-- The map on points induced by an indexed family of schemes over `T`. -/
abbrev smoothCoveringPointMap (family : ι → Over T) : (Σ i, (family i).left) → T :=
  fun p ↦ (family p.1).hom.base p.2

/-- The point map of an indexed family evaluates by its corresponding structure morphism. -/
@[simp] theorem smoothCoveringPointMap_apply
    (family : ι → Over T) (p : Σ i, (family i).left) :
    smoothCoveringPointMap family p = (family p.1).hom.base p.2 := rfl

/-- A smooth covering of `T` is an indexed family in the canonical smooth precoverage. -/
@[stacks 021Z]
abbrev SmoothCovering (family : ι → Over T) : Prop :=
  Presieve.ofArrows (fun i ↦ (family i).left) (fun i ↦ (family i).hom) ∈
    (Scheme.precoverage @Smooth).coverings T

end AlgebraicGeometry.Scheme
