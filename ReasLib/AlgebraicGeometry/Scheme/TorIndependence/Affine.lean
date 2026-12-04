/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor independence in the affine scheme setting

This module brings together affine schemes and Tor independence for schemes over a
common base. The latter is defined by Tor independence of the two stalk rings over
the base stalk at each pair of points with the same image.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
