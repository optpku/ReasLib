/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Ph
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# h covering families of schemes

This module defines h covering families in terms of local finite presentation
and proper-hypercovering families.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {ι : Type v}

/-- An h covering family consists of morphisms locally of finite presentation
which form a `PhCovering`. -/
class HCovering (family : ι → Over T) : Prop where
  /-- Every member of an h covering is locally of finite presentation. -/
  locallyOfFinitePresentation : ∀ i, LocallyOfFinitePresentation (family i).hom
  /-- The underlying family is a `PhCovering`. -/
  toPhCovering :
    AlgebraicGeometry.PhCovering (fun i ↦ (family i).left) (fun i ↦ (family i).hom)

end AlgebraicGeometry.Scheme
