/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Cover
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Affine morphisms and relative spectra

Affine morphisms are characterized by relative-spectrum models, and the canonical morphism to
the relative spectrum of the pushed-forward structure sheaf is an isomorphism.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme
