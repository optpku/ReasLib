/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension

/-!
# Saddle functions and coordinatewise closure

On a product of sets, an extended-real saddle function is concave in one variable and
convex in the other. The lower and upper simple extensions both recover the original
function on that product.

For bifunctions on real coordinate spaces, the module also defines convex and concave
closedness in each variable as equality with the corresponding coordinatewise closure.
It packages the convex closure in the second variable and concave closure in the first
with their fixed-point predicates.
-/

@[expose] public section

namespace Bifunction

/-- A saddle function on `C × D` is a bifunction that is either concave-convex
or convex-concave. -/
def IsSaddleFunctionOn {U X : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X]
    (C : Set U) (D : Set X)
    (K : U → X → EReal) : Prop :=
  IsConcaveConvexOn C D K ∨ IsConvexConcaveOn C D K

/-- The lower/upper simple extensions of `K` are the pair consisting of
its lower simple extension and its upper simple extension. -/
noncomputable abbrev simpleExtensions {U X : Type*}
    (C : Set U) (D : Set X)
    (K : U → X → EReal) :
    (U → X → EReal) ×
      (U → X → EReal) :=
  (lowerSimpleExtension C D K, upperSimpleExtension C D K)

/-- If `u ∈ C` and `v ∈ D`, then the lower and upper
simple extensions `K₁` and `K₂` both agree with `K` at `(u, v)`. -/
lemma simpleExtensions_eq_on_product {U X : Type*}
    {C : Set U} {D : Set X}
    {K : U → X → EReal}
    {u : U} {v : X}
    (hu : u ∈ C) (hv : v ∈ D) :
    lowerSimpleExtension C D K u v = K u v ∧
      upperSimpleExtension C D K u v = K u v := by
  -- Prove the two agreement statements separately, one for each simple extension.
  constructor
  · exact lowerSimpleExtension_apply_of_mem hu hv
  · exact upperSimpleExtension_apply_of_mem hu hv

/-- A bifunction is convex-closed in the second variable when it agrees with its
convex closure in that variable. -/
def IsConvexClosedInSecond {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  K = convexClosureInSecond K

/-- A bifunction is concave-closed in the second variable when it agrees with its
concave closure in that variable. -/
def IsConcaveClosedInSecond {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  K = concaveClosureInSecond K

/-- A bifunction is concave-closed in the first variable when it agrees with its
concave closure in that variable. -/
def IsConcaveClosedInFirst {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  K = concaveClosureInFirst K

/-- A bifunction is convex-closed in the first variable when it agrees with its
convex closure in that variable. -/
def IsConvexClosedInFirst {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  K = convexClosureInFirst K

/-- The closure data attached to a bifunction: the two coordinatewise closures and the
corresponding fixed-point predicates. -/
structure ConvexConcaveClosurePackage (m n : ℕ) where
  cl_v : (Fin m → ℝ) → (Fin n → ℝ) → EReal
  cl_u : (Fin m → ℝ) → (Fin n → ℝ) → EReal
  convexClosedInV : Prop
  concaveClosedInU : Prop

/-- The convex closure in `v`, the concave closure in `u`, and the
corresponding fixed-point predicates canonically attached to an `EReal`-valued bifunction
`K`. -/
noncomputable def convexConcaveClosureData {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : ConvexConcaveClosurePackage m n :=
  let clV := convexClosureInSecond K
  let clU := concaveClosureInFirst K
  { cl_v := clV
    cl_u := clU
    convexClosedInV := K = clV
    concaveClosedInU := K = clU }

end Bifunction
