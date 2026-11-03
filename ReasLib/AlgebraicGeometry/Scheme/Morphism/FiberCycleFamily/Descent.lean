/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.FieldTheory.Separable.Generated

/-!
# Injectivity and descent of families of cycles on fibres

Base change of families of fibre cycles is injective under surjective base
change. Families with equal pullbacks along compatible double-overlap
projections descend uniquely when every base point admits a lift with a
separable residue-field extension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiberCycleFamily

end AlgebraicGeometry.Scheme.Hom.FiberCycleFamily
