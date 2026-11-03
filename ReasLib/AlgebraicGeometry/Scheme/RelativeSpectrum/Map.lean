/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.UniversalMap

/-!
# Morphisms of the affine-glued relative spectra

An algebra map acts on every affine chart by the actual contravariant `Spec`
map. A colimit descent glues these maps to a morphism of the constructed schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {A B C : S.QcAlgebraUnder}

end AlgebraicGeometry.Scheme
