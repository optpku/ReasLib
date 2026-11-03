/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Catenary
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.RingTheory.Catenary.Universally
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locality of universal catenarity

Open-cover and affine-coordinate-ring criteria for universal catenarity of locally Noetherian
schemes.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable (S : Scheme.{u}) [IsLocallyNoetherian S]

end AlgebraicGeometry
