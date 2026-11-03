/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.HasLimits
public import ReasLib.CategoryTheory.InverseSystem.Preorder
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleFullyFaithful

/-!
# Sections of the étale inverse image along inverse systems

Stage diagrams and canonical colimit comparisons for sections of the
étale-to-pro-étale inverse image along cones in the pro-étale site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {I : Type u} [Preorder I]
variable {X : Scheme.{u}}
variable [∀ P : X.Etaleᵒᵖ ⥤ Type (u + 1), (etaleToProEt X).op.HasLeftKanExtension P]
variable [HasWeakSheafify (ProEt.topology X) (Type (u + 1))]

section proEtStages

variable (D : OrderDual I ⥤ X.ProEt)

variable (c : Cone D)

end proEtStages

section etaleStages

variable (E : OrderDual I ⥤ X.Etale)

variable (c : Cone (E ⋙ etaleToProEt X))

end etaleStages

variable [Nonempty I] [IsDirected I (· ≤ ·)]

section proEtStages

variable (D : OrderDual I ⥤ X.ProEt)
variable [∀ {i j : I} (hij : i ≤ j),
    IsAffineHom (OrderDualInverseSystem.transitionMap D hij).left]
variable [∀ i : I, CompactSpace (D.obj (OrderDual.toDual i)).left]
variable [∀ i : I, QuasiSeparatedSpace (D.obj (OrderDual.toDual i)).left]
variable (c : Cone D)
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1)))

end proEtStages

section etaleStages

variable (E : OrderDual I ⥤ X.Etale)
variable [∀ {i j : I} (hij : i ≤ j),
    IsAffineHom (OrderDualInverseSystem.transitionMap (E ⋙ etaleToProEt X) hij).left]
variable [∀ i : I, CompactSpace ((E ⋙ etaleToProEt X).obj (OrderDual.toDual i)).left]
variable [∀ i : I, QuasiSeparatedSpace ((E ⋙ etaleToProEt X).obj (OrderDual.toDual i)).left]
variable (c : Cone (E ⋙ etaleToProEt X))
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1)))

end etaleStages

end AlgebraicGeometry.Scheme
