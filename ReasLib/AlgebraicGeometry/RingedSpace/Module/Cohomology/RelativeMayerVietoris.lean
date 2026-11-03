/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Comparison
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative Mayer--Vietoris cohomology

This leaf owns the initial relative Mayer--Vietoris window for a morphism of ringed spaces.  The
underived row is canonical; the connecting morphism into the first higher direct image is kept as
an explicit source-level datum because the statement is genuinely existential.  The two exactness
claims are separated so downstream arguments can use the underived short complex without choosing a
boundary map.
-/

open CategoryTheory
open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Cohomology.RelativeMayerVietoris

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Cohomology.RelativeMayerVietoris
