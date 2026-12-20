/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.RingTheory.Regular.GRing

/-!
# Schemes with G-ring stalks

A scheme has G-ring stalks when every structure-sheaf stalk is a G-ring.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme whose structure-sheaf stalks are all G-rings. -/
class HasGRingStalks (S : Scheme.{u}) : Prop where
  /-- Every stalk of the structure sheaf is a G-ring. -/
  isGRing_stalk : ∀ x : S, IsGRing (S.presheaf.stalk x)

attribute [instance] HasGRingStalks.isGRing_stalk

end AlgebraicGeometry.Scheme
