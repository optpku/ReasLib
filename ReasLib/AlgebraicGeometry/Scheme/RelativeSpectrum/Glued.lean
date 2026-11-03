/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Realization

/-!
# The relative spectrum glued from affine section spectra

The affine-open section spectra form an equifibered diagram over the native
directed affine cover. Its scheme colimit and structure morphism supply an
equipped realization, including actual identifications with the affine pieces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme
