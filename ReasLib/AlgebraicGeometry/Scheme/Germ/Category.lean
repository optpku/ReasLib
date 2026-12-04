/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Germ

/-!
# Representatives of scheme germ morphisms

This module re-exports scheme germs and the representatives of their morphisms. A germ is a
scheme with a distinguished point. A representative is a point-preserving morphism defined on an
open neighborhood of the source point. The exported API includes agreement on a smaller
neighborhood and the restriction used to compose representatives.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Germ

end AlgebraicGeometry.Scheme.Germ
