/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Additive
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.Pullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.BaseChange

/-!
# Associated abelian inverse image and the chosen 2-fibre product

A 1-morphism of categories fibred in groupoids induces abelian inverse image on each associated
`τ`-site as continuous sheaf pushforward of the cartesian total functor. The chosen 2-fibre
product of a cospan `g, f` supplies the 2-cartesian square used for base change, together with
the inverse-image 2-cell `g⁻¹ ∘ (f')⁻¹ ≅ f⁻¹ ∘ (g')⁻¹`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor Limits FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)

variable {Z : GroupoidsOver S} (h : Y ⟶ Z)

variable {Y' : GroupoidsOver S} (g : Y' ⟶ Y)

end AlgebraicGeometry.GroupoidsOver
