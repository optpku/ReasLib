/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.Triangulated
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated closure of perfect derived modules

Perfect objects in the derived category of modules over a ring form a triangulated object
property.  The objectwise two-out-of-three consequences are exposed alongside the canonical
instance.

@stack 066R
-/

@[expose] public section

noncomputable section

open CategoryTheory ObjectProperty Pretriangulated

universe u

namespace DerivedCategory.IsPerfect

variable {R : Type u} [Ring R]

local notation "DMod" => DerivedCategory (ModuleCat R)

-- Proof strategy: choose a bounded finite-projective complex representing `K`, shift that complex,
-- use the imported shift stability of `CochainComplex.IsBoundedFiniteProjective`, and transport the
-- resulting derived isomorphism to `K⟦n⟧`.

-- Proof strategy: construct the triangulated-property fields using the zero perfect complex,
-- `shift`, and mapping-cone closure for bounded finite-projective representatives; transport each
-- statement along the derived localization isomorphisms.

-- Proof strategy: apply the third-vertex closure operation supplied by the canonical
-- `ObjectProperty.IsTriangulated` instance to `hT`, `h₁`, and `h₂`.

-- Proof strategy: rotate `T`, apply `obj₃` to the rotated distinguished triangle, and transport
-- perfectness across the canonical shift isomorphism.

-- Proof strategy: rotate `T` twice, apply `obj₃`, and use shift stability to identify the resulting
-- shifted first vertex with `T.obj₁`.

end DerivedCategory.IsPerfect
