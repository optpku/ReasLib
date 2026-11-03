/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard.BaseChange

/-!
# Directed-affine descent of standard covers

This leaf owns descent and eventual-equality statements for finite affine
standard covers. It is independent of the Grothendieck topology and
presheaf-extension machinery.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

noncomputable section

namespace StandardTopology
namespace Affine

namespace Refinement

end Refinement
end Affine
end StandardTopology

end

end AlgebraicGeometry
