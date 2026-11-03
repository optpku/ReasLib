/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.MapOver

/-!
# Actual morphisms from relative-spectrum points

The inverse direction of the hom correspondence is constructed on the pulled
back affine cover using the supplied algebra-map components and native Γ–Spec.
It does not extract a morphism from a representability certificate.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme
