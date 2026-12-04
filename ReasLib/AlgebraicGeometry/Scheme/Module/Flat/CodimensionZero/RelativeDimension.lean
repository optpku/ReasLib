/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.FlatPointClosure.GenericFlatness
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.CodimensionZero
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField

/-!
# Flatness in codimension zero and relative dimension

This module re-exports the setting for module flatness in codimension zero,
support of modules on ringed spaces, and the flat point-closure context for
relative associated points. It also exposes pointwise bounds on fibre
dimension, relative dimension specified by equidimensional nonempty fibres,
and the induced extensions of residue fields.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.flatOverInCodimensionZero

end AlgebraicGeometry.Scheme.Modules.flatOverInCodimensionZero
