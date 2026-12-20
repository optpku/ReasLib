/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Finite-support quotients and their colimit presentation

Supported sections on finite locally closed supports generate an abelian group
modulo addition and compatibility with enlargement of support.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.FiniteSupportColimit

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]

/-- A locally closed subset is eligible when it is the image of an immersion
whose composite to the base is finite. -/
def Eligible (V : Y.Etale) (Z : LocallyCloseds (baseChangeScheme f V)) : Prop :=
  ∃ (T : Scheme.{u}) (ι : T ⟶ baseChangeScheme f V),
    IsImmersion ι ∧ IsFinite (ι ≫ baseChangeToBase f V) ∧ Set.range ι = (Z : Set _)

/-- Finite supports with ambient opens in which they are closed, ordered by
enlarging the support and shrinking the ambient open. -/
abbrev Index (V : Y.Etale) :=
  {p : LocallyCloseds (baseChangeScheme f V) × OrderDual ((baseChangeScheme f V).Opens) //
    Eligible f V p.1 ∧
      (p.1 : Set (baseChangeScheme f V)) ⊆
        ((OrderDual.ofDual p.2 : (baseChangeScheme f V).Opens) : Set (baseChangeScheme f V)) ∧
      IsClosed ((OrderDual.ofDual p.2).ι ⁻¹' (p.1 : Set (baseChangeScheme f V)))}

namespace Index

variable {f} {V : Y.Etale}

/-- The locally closed support of an index. -/
abbrev subset (A : Index f V) : LocallyCloseds (baseChangeScheme f V) := A.val.1

/-- The ambient open of a support presentation. -/
abbrev ambient (A : Index f V) : (baseChangeScheme f V).Opens := OrderDual.ofDual A.val.2

omit [LocallyQuasiFinite f] in
/-- An index has an eligible support closed in its ambient open. -/
theorem spec (A : Index f V) : Eligible f V A.subset ∧
    (A.subset : Set (baseChangeScheme f V)) ⊆ A.ambient ∧
      IsClosed (A.ambient.ι ⁻¹' (A.subset : Set (baseChangeScheme f V))) :=
  A.property

omit [LocallyQuasiFinite f] in
/-- The support of an index is contained in its ambient open. -/
theorem subset_le_ambient (A : Index f V) :
    (A.subset : Set (baseChangeScheme f V)) ⊆ A.ambient :=
  A.property.2.1

omit [LocallyQuasiFinite f] in
/-- The support of an index is closed in its ambient open. -/
theorem isClosed_in_ambient (A : Index f V) :
    IsClosed (A.ambient.ι ⁻¹' (A.subset : Set _)) := A.property.2.2

omit [LocallyQuasiFinite f] in
/-- Index inequalities enlarge supports and shrink ambient opens. -/
theorem le_iff (A B : Index f V) :
    A ≤ B ↔ A.subset ≤ B.subset ∧ B.ambient ≤ A.ambient := Iff.rfl

end Index

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- An index inequality gives the inclusion of its smaller ambient open. -/
def ambientHom {V : Y.Etale} {A B : Index f V} (h : A ≤ B) :
    mk (B.ambient.ι ≫ baseChangeToSource f V) ⟶
      mk (A.ambient.ι ≫ baseChangeToSource f V) :=
  MorphismProperty.Over.homMk
    ((baseChangeScheme f V).homOfLE (U := B.ambient) (V := A.ambient) h.2)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun k : B.ambient.toScheme ⟶ baseChangeScheme f V =>
        k ≫ baseChangeToSource f V)
        (Scheme.homOfLE_ι (baseChangeScheme f V) (U := B.ambient) (V := A.ambient) h.2)))

end AlgebraicGeometry.Scheme.Etale.FiniteSupportColimit

end
