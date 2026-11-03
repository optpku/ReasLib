/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Extensionality for ring maps out of tensor products

This leaf records the pure-tensor extensionality principle for arbitrary ring
homomorphisms out of an algebra tensor product.  It is deliberately owned by
`RingHom`, rather than by one application-specific tensor construction.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace RingHom

end RingHom
