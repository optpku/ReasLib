/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Size

/-!
# Representable presentations on size-closed big fppf sites

Directed affine thickening colimits and countable étale atlases give
representable presentations of sheaves on a fixed size-closed big fppf site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsDirectedAffineThickeningColimit

end IsDirectedAffineThickeningColimit

namespace ChosenBigFppfSite
namespace IsCoequalizerOfRepresentables

end IsCoequalizerOfRepresentables

namespace IsAlgebraicSpace

end IsAlgebraicSpace

namespace IsCoequalizerOfRepresentables

end IsCoequalizerOfRepresentables
end ChosenBigFppfSite

end AlgebraicGeometry
