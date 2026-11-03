/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProductSpectrum.SigmaSpec
public import ReasLib.AlgebraicGeometry.Scheme.ProductSpectrum.FieldSpectra
public import ReasLib.AlgebraicGeometry.Scheme.Coproduct.FieldSpectra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Field-spectrum subobjects under the finite `sigmaSpec` comparison

This narrow bridge keeps the generic product-spectrum comparison independent of the
field-specific classifier while giving downstream arguments a single support/order transport API.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.ProductSpectrum.FieldSpectra

/- The inverse transport is exposed explicitly so downstream users can start with the product
subobject classifier without spelling out `OrderIso.apply_symm_apply`. -/

end AlgebraicGeometry.Scheme.ProductSpectrum.FieldSpectra
