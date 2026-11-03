/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.WLocalHull.AlongClosed

/-!
# Specializing localization of the w-localization along a closed stratum

The ring obtained by first forming the w-localization `A_w` and then
specializing along `V(I A_w)`.
-/

@[expose] public section

universe u

open Algebra.WLocalHull

#check (Algebra.WLocalHull.alongClosed :
  (A : Type u) → [CommRing A] → Ideal A → Type u)

