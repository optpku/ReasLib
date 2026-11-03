/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.VirtualNormalBundle
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle

open AlgebraicGeometry CategoryTheory

universe u

/- Remark 42.54.11 (Variant for immersions): a virtual normal bundle records an explicit
finite locally free module and a quotient of its dual onto the conormal sheaf. -/

/- The completed bivariant class is independent
of the chosen factorization as a closed immersion followed by an open immersion. -/

