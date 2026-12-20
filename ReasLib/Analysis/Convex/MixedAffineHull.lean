/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MixedHull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
-/

/-! # Affine hulls and affine independence of mixed sets -/

public section

/-- The mixed affine hull is the affine span of the mixed convex hull of the points `S₀` and
directions `S₁`. It is the smallest affine set containing `S₀` and closed under translation
along the directions in `S₁`. -/
@[expose] def mixedAffineHull {n : Nat} (S₀ S₁ : Set (Fin n → Real)) : Set (Fin n → Real) :=
  (affineSpan Real (mixedConvexHull S₀ S₁) : Set (Fin n → Real))

/-- With an empty point set, the mixed affine hull is empty for every direction set. -/
theorem mixedAffineHull_empty_points {n : Nat} (S₁ : Set (Fin n → Real)) :
    mixedAffineHull (n := n) (∅ : Set (Fin n → Real)) S₁ = (∅ : Set (Fin n → Real)) := by
  rw [mixedAffineHull, mixedConvexHull_empty_points, AffineSubspace.span_empty,
    AffineSubspace.bot_coe]

/-- The point and direction families are mixed affinely independent when the dimension of
the direction submodule of their mixed affine span equals their total cardinality minus one,
counting points and directions separately and using natural-number subtraction. -/
@[expose] def IsMixedAffinelyIndependent {n : Nat} (S₀ S₁ : Finset (Fin n → Real)) : Prop :=
  let m := S₀.card + S₁.card
  Module.finrank Real (affineSpan Real (mixedConvexHull (S₀ : Set (Fin n → Real))
    (S₁ : Set (Fin n → Real)))).direction = m - 1
