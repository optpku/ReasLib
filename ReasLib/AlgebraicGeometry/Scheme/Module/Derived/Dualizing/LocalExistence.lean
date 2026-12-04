/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open

/-!
# Local duality and Noetherian open subschemes

This module re-exports the locality machinery for dualizing complexes together
with the Noetherian instances for open subschemes. The latter let an open of a
Noetherian scheme inherit Noetherianness in both the restriction and the open-scheme
presentations.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
