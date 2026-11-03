/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AssociatedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.NoetherDifferent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Discriminant
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein.QuasiFinite
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Gorenstein differents

This file records the intrinsic different statements for quasi-finite Gorenstein
morphisms of Noetherian schemes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
  CategoryTheory.Limits SheafOfModules
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
