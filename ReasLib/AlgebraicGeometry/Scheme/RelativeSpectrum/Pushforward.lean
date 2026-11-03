/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Construction

/-!
# Relative spectra of pushed-forward structure sheaves

This file constructs the canonical map from a scheme to an explicit relative-spectrum model
of the pushforward of its structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Opposite
open RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme
