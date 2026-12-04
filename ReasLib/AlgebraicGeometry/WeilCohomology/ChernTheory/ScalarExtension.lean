/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.AlgebraicGeometry.WeilCohomology.ChernTheory

/-!
# Scalar extension imports for Chern theory

This module re-exports Chern theory in Weil cohomology, base change of schemes
over field spectra, and pullback on Picard groups. It also exposes the maps on
tensor products used to extend coefficients.
-/

@[expose] public section

noncomputable section

universe u v w x y z q w' x' y' z' q'

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WeilCohomology.ChernTheory

namespace ScalarExtension

end ScalarExtension

end WeilCohomology.ChernTheory
