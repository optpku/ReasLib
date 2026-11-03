/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Submersive morphisms of algebraic stacks

A morphism of algebraic stacks is submersive when it induces a quotient map on
underlying point spaces, and universally submersive when every 2-fibre-product
base change is submersive. The defining quotient-map property uses the canonical
topology on points, with a comparison to any topology satisfying its atlas characterization.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Submersive

end Submersive

namespace UniversallySubmersive

end UniversallySubmersive

end AlgebraicGeometry.AlgebraicStack
