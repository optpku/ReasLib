/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingLocus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
public import ReasLib.AlgebraicGeometry.Scheme.AssociatedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Regular sections and invertible scheme modules

This module re-exports tensor-invertibility for scheme modules and the regularity
condition for global sections of module sheaves. A section is regular when the
induced morphism from the structure module is a monomorphism. The imports also cover
nonvanishing loci, associated points, and Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Invertible

end AlgebraicGeometry.Scheme.Modules.Invertible
