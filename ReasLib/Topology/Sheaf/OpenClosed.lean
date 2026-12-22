/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial.Basic
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.Topology.Sheaves.Pullback.Forget
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import Mathlib.Algebra.Category.Grp.Zero
public import ReasLib.Topology.Sheaf.Subset.General
public import ReasLib.Topology.Sheaf.Support
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Tactic.CrossRefAttribute

/-!
# The canonical sequence for an open subset and its closed complement

For an open subset `U ⊆ X`, this file packages the canonical maps
`j_! j^{-1} F ⟶ F ⟶ i_* i^{-1} F` before evaluating them at an individual sheaf.
The resulting functor to `ShortComplex` makes functoriality in `F` part of the construction,
rather than a separate collection of naturality lemmas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.OpenClosed

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-- The inclusion of the closed complement of an open subset. -/
abbrev complementInclusion (U : Opens X) :
    TopCat.subsetSpace ((U : Set X)ᶜ) ⟶ X :=
  TopCat.subsetInclusion ((U : Set X)ᶜ)

/-- Restriction to the closed complement of `U` followed by pushforward to `X`. -/
noncomputable def closedPart (U : Opens X) :
    X.Sheaf AddCommGrpCat.{u} ⥤ X.Sheaf AddCommGrpCat.{u} :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} (complementInclusion U) ⋙
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} (complementInclusion U)

/-- The unit `𝟭 ⟶ i_* i^{-1}` for the closed part. -/
noncomputable def closedUnit (U : Opens X) : 𝟭 _ ⟶ closedPart U :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
    (complementInclusion U)).unit

omit [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism of abelian sheaves vanishes if its stalk maps vanish. -/
private theorem hom_eq_zero_of_stalk_map_eq_zero {F G : X.Sheaf AddCommGrpCat.{u}}
    (φ : F ⟶ G)
    (h : ∀ x : X, (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom = 0) :
    φ = 0 := by
  apply (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_injective
  ext V s
  change φ.hom.app (Opposite.op V) s = 0
  apply TopCat.Presheaf.section_ext G V _ _
  intro x hx
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, h x]
  simp

omit [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
set_option backward.isDefEq.respectTransparency false in
/-- A pullback detects the stalk map at the image of a point. -/
private theorem stalk_isIso_of_pullback_map_isIso {Y : TopCat.{u}} (f : Y ⟶ X)
    {F G : X.Sheaf AddCommGrpCat.{u}} (φ : F ⟶ G)
    [IsIso ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map φ)] (x : Y) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map φ.hom) := by
  haveI : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).map φ).hom) :=
    Functor.map_isIso (TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) _
  haveI : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map φ.hom ≫
      (TopCat.Sheaf.stalkPullbackIso f G x).hom) := by
    rw [TopCat.Sheaf.stalkPullbackIso_hom_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (TopCat.Sheaf.stalkPullbackIso f G x).hom

end TopCat.Sheaf.OpenClosed

end

end
