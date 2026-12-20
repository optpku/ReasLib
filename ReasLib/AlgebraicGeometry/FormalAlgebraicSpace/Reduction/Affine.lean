/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Over

/-! # Reduction of directed affine thickening colimits -/

public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.AffineReduction

variable {S : Scheme.{u}}

/-- The empty scheme with its unique structure map to the base. -/
private abbrev emptyOver (S : Scheme.{u}) : Over S := Over.mk (Scheme.emptyTo S)

/-- The reduction of a selected affine stage, or the empty scheme for an empty index. -/
private def schemeFor {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) : Over S := by
  classical
  exact Over.reduction (if h : Nonempty Λ then D.obj (Classical.choice h) else emptyOver S)

/-- The empty sieve covers the empty scheme over the base in the fppf topology. -/
private theorem emptyCover :
    (⊥ : Sieve (emptyOver S)) ∈ (Scheme.fppfTopology.over S) (emptyOver S) := by
  rw [CategoryTheory.GrothendieckTopology.mem_over_iff, OrderIso.map_bot]
  change (⊥ : Sieve (∅ : Scheme.{u})) ∈ Scheme.fppfTopology (∅ : Scheme.{u})
  exact Scheme.bot_mem_grothendieckTopology _

/-- The section of a sheaf on the empty scheme obtained by empty-cover amalgamation. -/
private def emptySection (X : (Over S)ᵒᵖ ⥤ Type u)
    (hX : Presheaf.IsSheaf (Scheme.fppfTopology.over S) X) : X.obj (op (emptyOver S)) :=
  ((isSheaf_iff_isSheaf_of_type _ _).mp hX _ emptyCover).amalgamate
    (fun _ _ h ↦ False.elim h) (by intro _ _ _ _ _ _ _ h; exact h.elim)

/-- An element of the presheaf colimit is represented by an actual stage section. -/
private def representative {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S)
    (c : Cocone (D ⋙ yoneda)) (hc : IsColimit c) {T : Over S}
    (x : c.pt.obj (op T)) : Σ i, T ⟶ D.obj i :=
  let h := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op T)) hc) x
  ⟨h.choose, h.choose_spec.choose⟩

/-- The chosen representative maps to the original colimit section. -/
private theorem representative_spec {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S)
    (c : Cocone (D ⋙ yoneda)) (hc : IsColimit c) {T : Over S}
    (x : c.pt.obj (op T)) :
    (c.ι.app (representative D c hc x).1).app (op T)
      (representative D c hc x).2 = x :=
  (Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op T)) hc) x).choose_spec.choose_spec

variable {X : (Over S)ᵒᵖ ⥤ Type u}
variable (hX : ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
  (D : Λ ⥤ Over S), IsDirectedAffineThickeningColimit D X)

/-- The index chosen from the supplied affine presentation. -/
private abbrev index : Type u := hX.choose

/-- The order belonging to the chosen presentation index. -/
private abbrev indexOrder : Preorder (index hX) := hX.choose_spec.choose

/-- Directedness belonging to the chosen presentation index. -/
private theorem indexDirected :
    @IsDirected (index hX) (@LE.le (index hX) (indexOrder hX).toLE) :=
  hX.choose_spec.choose_spec.choose

/-- The diagram chosen from the supplied presentation hypothesis. -/
private def diagram :
    @CategoryTheory.Functor (index hX) (@Preorder.smallCategory _ (indexOrder hX))
      (Over S) inferInstance :=
  hX.choose_spec.choose_spec.choose_spec.choose

/-- The chosen diagram retains its supplied affine thickening and colimit properties. -/
private theorem presentation :
    @IsDirectedAffineThickeningColimit S (index hX) (indexOrder hX) (indexDirected hX)
      (diagram hX) X :=
  hX.choose_spec.choose_spec.choose_spec.choose_spec

/-- The reduction of a selected affine stage of a directed affine thickening presentation,
with the empty scheme when the index is empty. -/
def scheme : Over S := @schemeFor S (index hX) (indexOrder hX) (diagram hX)

end AlgebraicGeometry.FormalAlgebraicSpace.AffineReduction
