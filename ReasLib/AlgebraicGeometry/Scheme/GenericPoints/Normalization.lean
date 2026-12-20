/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct

/-!
# Normalization through generic-point residue fields

This leaf gives the absolute normalization notation used throughout scheme
arguments and records the coverage of the generic points of a relative
normalization by generic points of its source.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme

variable (X : Scheme.{u})
variable [QuasiCompact (genericPointSpectrumCoproductTo X)]
variable [QuasiSeparated (genericPointSpectrumCoproductTo X)]

/-- The underlying scheme `X^ν`, obtained by normalizing the generic-point coproduct map. -/
noncomputable abbrev normalization : Scheme.{u} :=
  (genericPointSpectrumCoproductTo X).normalization

/-- The canonical normalization morphism `X.normalization ⟶ X`. -/
noncomputable abbrev normalizationTo :
    X.normalization ⟶ X :=
  (genericPointSpectrumCoproductTo X).fromNormalization

/-- The absolute normalization is the relative normalization of the generic-point coproduct map. -/
@[simp]
theorem normalization_eq :
    X.normalization = (genericPointSpectrumCoproductTo X).normalization := rfl

/-- The absolute normalization morphism is the relative normalization morphism of the generic-point
coproduct map. -/
@[simp]
theorem normalizationTo_eq :
    X.normalizationTo = (genericPointSpectrumCoproductTo X).fromNormalization := rfl

end Scheme

namespace Scheme.Hom

end Scheme.Hom

end AlgebraicGeometry
