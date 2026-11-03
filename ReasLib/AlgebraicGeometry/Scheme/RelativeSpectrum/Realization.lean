/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Basis.Basic
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Sections

/-!
# Realizations of relative spectra

This module specializes basis-indexed scheme gluing to the spectra of section
rings of a quasi-coherent algebra sheaf.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

namespace RelativeSpectrumRealization

end RelativeSpectrumRealization

end AlgebraicGeometry.Scheme
