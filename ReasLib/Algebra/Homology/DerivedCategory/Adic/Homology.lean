/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.Algebra.Homology.DerivedCategory.Adic.ZModPow
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology

/-!
# Inverse-limit homology of a Cartesian system of perfect complexes

The `ℤ_[ℓ]`-modules `H_∞^i = lim H^i(K_n)` attached to a compatible family of
perfect complexes over `ZMod (ℓ ^ (n + 1))`, together with the induced
endomorphisms `π_∞^i` and their extensions of scalars to `ℚ_[ℓ]`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.DerivedCategory.IsPerfect

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable (K : (n : ℕ) → DerivedCategory (ModuleCat.{u} (ZMod (ℓ ^ (n + 1)))))
variable (π : ∀ n, End (K n))

/-- Homology of `K n` in degree `i`, restricted to a `ℤ_[ℓ]`-module along
`PadicInt.toZModPow (n + 1)`. -/
noncomputable def homologyStage (i : ℤ) (n : ℕ) : ModuleCat.{u} ℤ_[ℓ] :=
  (ModuleCat.restrictScalars (PadicInt.toZModPow (n + 1))).obj
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (ZMod (ℓ ^ (n + 1)))) i).obj (K n))

/-- The endomorphism of a homology stage induced by `π n`. -/
noncomputable def homologyStageEnd (i : ℤ) (n : ℕ) :
    homologyStage K i n ⟶ homologyStage K i n :=
  (ModuleCat.restrictScalars (PadicInt.toZModPow (n + 1))).map
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (ZMod (ℓ ^ (n + 1)))) i).map (π n).asHom)

end CategoryTheory.DerivedCategory.IsPerfect
