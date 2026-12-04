/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality

/-!
# Stalkwise depth and locality of dualizing complexes

This module re-exports the depth conditions for coherent modules on locally
Noetherian schemes, including Serre's condition `(S_k)` expressed in terms of
stalks. It also exposes the locality imports for dualizing complexes, which connect
derived pullback and the Koszul construction on principal opens with the intrinsic
theory of dualizing complexes.
-/

@[expose] public section

open AlgebraicGeometry
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

end AlgebraicGeometry.Scheme.IsDualizingComplex
