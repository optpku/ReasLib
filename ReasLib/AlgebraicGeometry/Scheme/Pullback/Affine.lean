/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Affine and separated morphisms in scheme pullbacks

This module re-exports the theories of affine and separated morphisms of
schemes. They characterize affineness by inverse images of affine opens and
separatedness by the diagonal in a fiber product, and provide stability under
base change for both properties.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace Scheme.Pullback

end Scheme.Pullback

end AlgebraicGeometry
