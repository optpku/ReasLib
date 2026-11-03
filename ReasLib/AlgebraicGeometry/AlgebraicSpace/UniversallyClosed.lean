/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Defs.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversalHomeomorphism

/-!
# Closed morphisms of algebraic spaces

A morphism of algebraic spaces is closed when it induces a closed map on
underlying point spaces, and universally closed when every base change is closed.
Closedness uses the canonical topology on `Points`; equivalent presentations of
that topology remain explicit parameters in the characterization theorems.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Closed

end Closed

namespace UniversallyClosed

end UniversallyClosed

namespace UniversallyClosed

end UniversallyClosed

end AlgebraicGeometry.AlgebraicSpace
