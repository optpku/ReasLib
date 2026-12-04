/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
import ReasLib.Algebra.Module.FinitePresentation.Relative.BaseChange

/-!
# Relative finite presentation and composition of scheme morphisms

This module re-exports relative finite presentation for scheme modules, which
is tested on sections over compatible affine opens. It also exposes the
finite-presentation condition for scheme morphisms, combining local finite
presentation with quasi-compactness and quasi-separatedness.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules
namespace IsFinitePresentationOver

end IsFinitePresentationOver
end Scheme.Modules
end AlgebraicGeometry
