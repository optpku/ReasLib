/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Pushforward.FlatCoefficients
public import ReasLib.CategoryTheory.Monoidal.Closed.AdjunctionComparison

/-!
# Pairing tools for relative dualizing complexes

This module brings together the relative dualizing and sheaf-valued trace interfaces,
the cohomology and tensor products used for pseudo-coherent pushforward, and the
internal-Hom comparison for a monoidal adjunction. The comparison maps the
right adjoint applied to an internal Hom to the internal Hom of the images.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
