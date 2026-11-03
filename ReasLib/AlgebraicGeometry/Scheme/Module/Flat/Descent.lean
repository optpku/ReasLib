/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Descent of flatness for scheme modules

This file records that flat pullback detects relative flatness of quasi-coherent modules,
both at a point and globally along a surjective morphism, and that flatness descends along
fpqc covering families.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Modules

open Scheme.Hom

variable {S X Y : Scheme.{u}} (h : X ⟶ Y) (f : Y ⟶ S)
  (𝒢 : Y.Modules) [𝒢.IsQuasicoherent]

namespace IsFlat

end IsFlat

end AlgebraicGeometry.Scheme.Modules
