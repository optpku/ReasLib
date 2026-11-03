/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Nagata
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.RingTheory.Normal.Nagata.Field

/-!
# Normalization of schemes locally of finite type over a field

This module packages absolute normalization as a scheme over the same field and records its
finiteness, component decomposition, and preservation properties.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The normalization of a scheme over a field, with structure morphism induced through the
normalization morphism. -/
noncomputable def normalization
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [QuasiCompact (genericPointSpectrumCoproductTo X.left)]
    [QuasiSeparated (genericPointSpectrumCoproductTo X.left)] : SchemeOverField k :=
  Over.mk (X.left.normalizationTo ≫ X.hom)

namespace Normalization

/-- The normalization of a reduced irreducible-component subscheme, equipped with its canonical
structure morphism to the base field. -/
noncomputable def irreducibleComponentNormalization
    (X : SchemeOverField k) (Z : irreducibleComponents X.left)
    [QuasiCompact (genericPointSpectrumCoproductTo
      (X.left.irreducibleComponentSubscheme Z))]
    [QuasiSeparated (genericPointSpectrumCoproductTo
      (X.left.irreducibleComponentSubscheme Z))] : SchemeOverField k :=
  Over.mk (((X.left.irreducibleComponentSubscheme Z).normalizationTo ≫
    X.left.irreducibleComponentSubschemeι Z) ≫ X.hom)

end Normalization

end AlgebraicGeometry.SchemeOverField
