/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyOpen.Affine

/-!
# Universal openness and base change along inverse systems

This module re-exports the theory of universally open morphisms, which
induce open maps after arbitrary base change, and the theory of quasi-finite
morphisms. The exports also include pullbacks of morphisms to stages of an
inverse system with affine transition maps and to its limit.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Limit
namespace QcqsMorphismBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}} {i0 : I} {X0 Y0 : Scheme.{u}}
variable [CompactSpace (D.obj i0)] [QuasiSeparatedSpace (D.obj i0)]
variable [CompactSpace X0] [QuasiSeparatedSpace X0]
variable [CompactSpace Y0] [QuasiSeparatedSpace Y0]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

end QcqsMorphismBaseChange
end Limit
end Scheme
end AlgebraicGeometry
