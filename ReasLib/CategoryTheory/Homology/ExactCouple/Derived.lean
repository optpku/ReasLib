/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/ExactCouple.lean
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact
public import ReasLib.CategoryTheory.Homology.ExactCouple
import Mathlib.CategoryTheory.Abelian.Refinements
import ReasLib.CategoryTheory.Subobject.Image
import ReasLib.CategoryTheory.Subobject.Limits
import ReasLib.Tactic.StacksAttribute

/-! # The derived exact couple and its functoriality -/

@[expose] public section

namespace CategoryTheory.ExactCouple

open Limits Category Preadditive

variable {C : Type*} [Category* C] [Abelian C] (X : ExactCouple C)

/-- `Ker d ⊆ Ker (g ∘ f)`: the cycles of `X.dComplex` are killed by `f ≫ g`. -/
@[reassoc (attr := simp)]
lemma iCycles_f_g : X.dComplex.iCycles ≫ X.f ≫ X.g = 0 := by
  rw [← d_def, ← dComplex_g, ShortComplex.iCycles_g]

/-- `Ker d` is killed by `d` (the simp-normal form of `X.dComplex.iCycles_g`, whose `X.dComplex.g`
`simp` displays as `X.d`). -/
@[reassoc (attr := simp)]
lemma iCycles_d : X.dComplex.iCycles ≫ X.d = 0 := X.dComplex.iCycles_g

/-- `d` is killed by the projection to the opcycles (the simp-normal form of
`X.dComplex.f_pOpcycles`). -/
@[reassoc (attr := simp)]
lemma d_pOpcycles : X.d ≫ X.dComplex.pOpcycles = 0 := X.dComplex.f_pOpcycles

/-- `α' : Im α ⟶ Im α`, the endomorphism of `A' = Im α` induced by `α`. -/
@[stacks 011S "endomorphism of the derived outer object"]
noncomputable def α' : Abelian.image X.α.asHom ⟶ Abelian.image X.α.asHom :=
  Abelian.image.ι X.α.asHom ≫ Abelian.factorThruImage X.α.asHom

/-- A map `g` between images of `a` and `b` lying over `p` is compatible with the projections. -/
private lemma factorThruImage_comp_eq_of_comp_ι {A B : C} {a : A ⟶ A} {b : B ⟶ B} {p : A ⟶ B}
    (h : a ≫ p = p ≫ b) {g : Abelian.image a ⟶ Abelian.image b}
    (hg : g ≫ Abelian.image.ι b = Abelian.image.ι a ≫ p) :
    Abelian.factorThruImage a ≫ g = p ≫ Abelian.factorThruImage b := by
  rw [← cancel_mono (Abelian.image.ι b), assoc, hg, ← assoc, Abelian.image.fac, assoc,
    Abelian.image.fac, h]

/-- `α'` followed by the inclusion `Im α ⊆ A` is the inclusion followed by `α`. -/
@[reassoc (attr := simp)]
lemma α'_ι : X.α' ≫ Abelian.image.ι X.α.asHom = Abelian.image.ι X.α.asHom ≫ X.α.asHom := by
  unfold α'; rw [assoc, Abelian.image.fac]

/-- The projection `A ↠ Im α` followed by `α'` is `α` followed by the projection. -/
@[reassoc (attr := simp)]
lemma factorThruImage_α' :
    Abelian.factorThruImage X.α.asHom ≫ X.α' = X.α.asHom ≫ Abelian.factorThruImage X.α.asHom := by
  exact factorThruImage_comp_eq_of_comp_ι rfl X.α'_ι

/-- `f` followed by the projection `A ↠ Im α` vanishes, since `α ∘ f = 0`. -/
@[reassoc (attr := simp)]
lemma f_factorThruImage : X.f ≫ Abelian.factorThruImage X.α.asHom = 0 := by
  rw [← cancel_mono (Abelian.image.ι X.α.asHom), assoc, Abelian.image.fac, X.f_α, zero_comp]

/-- `f` maps `Ker d` into `Im α = Ker (A ↠ Coker α)`, by exactness at the target of `α`. -/
lemma iCycles_f_comp_cokernelπ : (X.dComplex.iCycles ≫ X.f) ≫ cokernel.π X.α.asHom = 0 := by
  have h₁ : (X.dComplex.iCycles ≫ X.f) ≫ X.g = 0 := by
    rw [assoc, ← d_def, X.dComplex.iCycles_g]
  have h₂ := (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).1 X.exact_α
  rw [← kernel.lift_ι X.g _ h₁, assoc, h₂, comp_zero]

/-- `f' : Ker d / Im d ⟶ Im α`, the morphism induced by `f` on `E' = Ker d / Im d` (it kills
`Im d` since `f ∘ d = 0`). -/
@[stacks 011S "map from the derived page to the image"]
noncomputable def f' : X.dComplex.homology ⟶ Abelian.image X.α.asHom :=
  X.dComplex.descHomology (kernel.lift (cokernel.π X.α.asHom) (X.dComplex.iCycles ≫ X.f)
    X.iCycles_f_comp_cokernelπ) (by
      rw [← cancel_mono (kernel.ι (cokernel.π X.α.asHom)), assoc, kernel.lift_ι, zero_comp,
        X.dComplex.toCycles_i_assoc, dComplex_f, d_f])

/-- `f'` composed with the quotient `Ker d ↠ E'` and the inclusion `Im α ⊆ A` is `f` on
`Ker d`. -/
@[reassoc (attr := simp)]
lemma homologyπ_f'_ι :
    X.dComplex.homologyπ ≫ X.f' ≫ Abelian.image.ι X.α.asHom = X.dComplex.iCycles ≫ X.f := by
  unfold f'; rw [ShortComplex.π_descHomology_assoc]; exact kernel.lift_ι _ _ _

/-- `f'` on the class of a cycle `k` is `f ∘ k`, viewed in `A`. -/
@[reassoc]
lemma liftCycles_homologyπ_f'_ι {T : C} (k : T ⟶ X.E) (hk : k ≫ X.dComplex.g = 0) :
    X.dComplex.liftCycles k hk ≫ X.dComplex.homologyπ ≫ X.f' ≫ Abelian.image.ι X.α.asHom =
      k ≫ X.f := by
  rw [homologyπ_f'_ι, ShortComplex.liftCycles_i_assoc]

/-- `g` lands in `Ker d`: `d ∘ g = 0`. -/
lemma g_dComplex_g : X.g ≫ X.dComplex.g = 0 := by
  rw [dComplex_g, g_d]

/-- `f` followed by `A →g Ker d ↠ E'` vanishes: `g ∘ f = d` is a boundary. -/
@[reassoc (attr := simp)]
lemma f_liftCycles_g_homologyπ :
    X.f ≫ X.dComplex.liftCycles X.g X.g_dComplex_g ≫ X.dComplex.homologyπ = 0 := by
  rw [ShortComplex.comp_liftCycles_assoc,
    X.dComplex.liftCycles_homologyπ_eq_zero_of_boundary _ (𝟙 _)
      (by rw [id_comp, dComplex_f, d_def])]

/-- `Ker α` is killed by `A →g Ker d ↠ E'`: by exactness at the source of `α`, an element of
`Ker α` is `f x`, and `g f x = d x` is a boundary. Proved by refinements. -/
lemma kernelι_comp_liftCycles_homologyπ :
    kernel.ι (Abelian.factorThruImage X.α.asHom) ≫
      X.dComplex.liftCycles X.g X.g_dComplex_g ≫ X.dComplex.homologyπ = 0 := by
  have h : (kernel.ι (Abelian.factorThruImage X.α.asHom)) ≫ X.α.asHom = 0 := by
    have h' := kernel.condition (Abelian.factorThruImage X.α.asHom) =≫ Abelian.image.ι X.α.asHom
    rwa [assoc, Abelian.image.fac, zero_comp] at h'
  obtain ⟨T, π, _, x, hx⟩ := X.exact_f.exact_up_to_refinements _ h
  dsimp only at x hx
  rw [← cancel_epi π, comp_zero, reassoc_of% hx, ShortComplex.comp_liftCycles_assoc,
    ShortComplex.comp_liftCycles_assoc,
    X.dComplex.liftCycles_homologyπ_eq_zero_of_boundary _ x (by rw [dComplex_f, d_def])]

/-- `g' : Im α ⟶ Ker d / Im d`, Stacks' `g ∘ α⁻¹`: the descent of `A →g Ker d ↠ E'` along the
epimorphism `A ↠ Im α`. -/
@[stacks 011S "map from the image to the derived page"]
noncomputable def g' : Abelian.image X.α.asHom ⟶ X.dComplex.homology :=
  Abelian.epiDesc (Abelian.factorThruImage X.α.asHom)
    (X.dComplex.liftCycles X.g X.g_dComplex_g ≫ X.dComplex.homologyπ)
    X.kernelι_comp_liftCycles_homologyπ

/-- `g'` on the class `α a` is the class of `g a` in `E'`. -/
@[reassoc (attr := simp)]
lemma factorThruImage_g' :
    Abelian.factorThruImage X.α.asHom ≫ X.g' =
      X.dComplex.liftCycles X.g X.g_dComplex_g ≫ X.dComplex.homologyπ := by
  unfold g'; exact Abelian.comp_epiDesc _ _ _

/-- `g' ∘ α' = 0`: on the class `α a`, `g' (α' (α a))` is the class of the cycle `g (α a) = 0`. -/
@[reassoc (attr := simp)]
lemma α'_g' : X.α' ≫ X.g' = 0 := by
  rw [← cancel_epi (Abelian.factorThruImage X.α.asHom), factorThruImage_α'_assoc,
    factorThruImage_g', comp_zero, ShortComplex.comp_liftCycles_assoc,
    X.dComplex.liftCycles_homologyπ_eq_zero_of_boundary _ 0 (by rw [X.α_g, zero_comp])]

/-- `f' ∘ g' = 0`, since `f ∘ g = 0`. -/
@[reassoc (attr := simp)]
lemma g'_f' : X.g' ≫ X.f' = 0 := by
  rw [← cancel_mono (Abelian.image.ι X.α.asHom),
    ← cancel_epi (Abelian.factorThruImage X.α.asHom), assoc,
    factorThruImage_g'_assoc, liftCycles_homologyπ_f'_ι, X.g_f, zero_comp, comp_zero]

/-- `α' ∘ f' = 0`, since `α ∘ f = 0`. -/
@[reassoc (attr := simp)]
lemma f'_α' : X.f' ≫ X.α' = 0 := by
  rw [← cancel_mono (Abelian.image.ι X.α.asHom), ← cancel_epi X.dComplex.homologyπ, assoc, α'_ι,
    homologyπ_f'_ι_assoc, X.f_α, comp_zero, zero_comp, comp_zero]

/-- Exactness of the derived couple at `A' →α' A' →g' E'`, i.e. `Ker g' = Im α'`. Stacks'
chase, by refinements: `a = α b` with `g' a = 0` gives `g b = d x = g f x`, so `b - f x = α y`
and `a = α' (α y)`. -/
lemma exact_α' : (ShortComplex.mk X.α' X.g' X.α'_g').Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T a ha
  dsimp only at a ha ⊢
  obtain ⟨T₁, π₁, _, b, hb⟩ :=
    surjective_up_to_refinements_of_epi (Abelian.factorThruImage X.α.asHom) a
  have hb' : b ≫ X.dComplex.liftCycles X.g X.g_dComplex_g ≫ X.dComplex.homologyπ = 0 := by
    rw [← factorThruImage_g', ← reassoc_of% hb, ha, comp_zero]
  rw [ShortComplex.comp_liftCycles_assoc] at hb'
  obtain ⟨T₂, π₂, _, x, hx⟩ :=
    (X.dComplex.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements _ _).1 hb'
  dsimp only at x hx
  have hsub : (π₂ ≫ b - x ≫ X.f) ≫ X.g = 0 := by
    rw [sub_comp, assoc, hx, d_def, assoc, sub_self]
  obtain ⟨T₃, π₃, _, y, hy⟩ := X.exact_α.exact_up_to_refinements _ hsub
  dsimp only at hy
  refine ⟨T₃, π₃ ≫ π₂ ≫ π₁, inferInstance, y ≫ Abelian.factorThruImage X.α.asHom, ?_⟩
  simp only [assoc]
  rw [factorThruImage_α', ← reassoc_of% hy, sub_comp, assoc, assoc, f_factorThruImage,
    comp_zero, sub_zero, hb]

/-- Exactness of the derived couple at `A' →g' E' →f' A'`, i.e. `Ker f' = Im g'`. Stacks'
chase, by refinements: a class `e = [z]` with `f' e = 0` has `f z = 0`, so `z = g y` and
`e = g' (α y)`. -/
lemma exact_g' : (ShortComplex.mk X.g' X.f' X.g'_f').Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T e he
  dsimp only at e he ⊢
  obtain ⟨T₁, π₁, _, z, hz, hz'⟩ := X.dComplex.eq_liftCycles_homologyπ_up_to_refinements e
  have hzf : z ≫ X.f = 0 := by
    rw [← liftCycles_homologyπ_f'_ι X z hz, ← assoc, ← hz', assoc, reassoc_of% he, zero_comp,
      comp_zero]
  obtain ⟨T₂, π₂, _, y, hy⟩ := X.exact_g.exact_up_to_refinements _ hzf
  dsimp only at hy
  refine ⟨T₂, π₂ ≫ π₁, inferInstance, y ≫ Abelian.factorThruImage X.α.asHom, ?_⟩
  rw [assoc, hz', assoc, factorThruImage_g', ShortComplex.comp_liftCycles_assoc,
    ShortComplex.comp_liftCycles_assoc]
  congr 2

/-- Exactness of the derived couple at `E' →f' A' →α' A'`, i.e. `Ker α' = Im f'`. Stacks'
chase, by refinements: `a = α b` with `α' a = 0` gives `α (α b) = 0`, so `α b = f x` with
`d x = g α b = 0`, and `a = f' [x]`. -/
lemma exact_f' : (ShortComplex.mk X.f' X.α' X.f'_α').Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T a ha
  dsimp only at a ha ⊢
  obtain ⟨T₁, π₁, _, b, hb⟩ :=
    surjective_up_to_refinements_of_epi (Abelian.factorThruImage X.α.asHom) a
  have hbα : (b ≫ X.α.asHom) ≫ X.α.asHom = 0 := by
    have h := (reassoc_of% hb) (X.α' ≫ Abelian.image.ι X.α.asHom)
    rw [reassoc_of% ha, zero_comp, comp_zero, factorThruImage_α'_assoc, Abelian.image.fac] at h
    rw [assoc]; exact h.symm
  obtain ⟨T₂, π₂, _, x, hx⟩ := X.exact_f.exact_up_to_refinements _ hbα
  dsimp only at x hx
  have hxd : x ≫ X.dComplex.g = 0 := by
    rw [dComplex_g, d_def, ← assoc, ← hx, assoc, assoc, X.α_g, comp_zero, comp_zero]
  refine ⟨T₂, π₂ ≫ π₁, inferInstance,
    X.dComplex.liftCycles x hxd ≫ X.dComplex.homologyπ, ?_⟩
  rw [← cancel_mono (Abelian.image.ι X.α.asHom)]
  simp only [assoc]
  rw [liftCycles_homologyπ_f'_ι, ← hx, reassoc_of% hb, Abelian.image.fac]

/-- The derived exact couple `(A', E', α', f', g') = (Im α, Ker d / Im d, α', f', g')` of
Stacks 011R (3). The five fields reduce to the image, homology and induced maps. -/
@[stacks 011R "(3) the derived couple `(Im α, Ker d/Im d, α', f', g')` is exact",
  stacks 011S "derived exact couple", simps]
noncomputable abbrev derived : ExactCouple C where
  A := Abelian.image X.α.asHom
  E := X.dComplex.homology
  α := .of X.α'
  f := X.f'
  g := X.g'
  exact_α := X.exact_α'
  exact_g := X.exact_g'
  exact_f := X.exact_f'

section Hom

variable {X} {Y : ExactCouple C} (t : X ⟶ Y)

/-- `t_A` maps `Im α` into `Im α = Ker (A ↠ Coker α)` of the target. -/
lemma Hom.image_ι_tA_cokernelπ : Abelian.image.ι X.α.asHom ≫ t.tA ≫ cokernel.π Y.α.asHom = 0 := by
  rw [← cancel_epi (Abelian.factorThruImage X.α.asHom), comp_zero, ← assoc, Abelian.image.fac,
    t.comm_α_assoc, cokernel.condition, comp_zero]

/-- `t_A' : Im α ⟶ Im α`, the restriction of `t_A` to the images of `α`. -/
noncomputable def Hom.tA' : Abelian.image X.α.asHom ⟶ Abelian.image Y.α.asHom :=
  kernel.lift (cokernel.π Y.α.asHom) (Abelian.image.ι X.α.asHom ≫ t.tA)
    (by rw [assoc, t.image_ι_tA_cokernelπ])

/-- `t_A'` followed by the inclusion `Im α ⊆ A` is the inclusion followed by `t_A`. -/
@[reassoc (attr := simp)]
lemma Hom.tA'_ι : t.tA' ≫ Abelian.image.ι Y.α.asHom = Abelian.image.ι X.α.asHom ≫ t.tA := by
  unfold tA'
  rw [kernel.lift_ι]

/-- The projection `A ↠ Im α` followed by `t_A'` is `t_A` followed by the projection. -/
@[reassoc (attr := simp)]
lemma Hom.factorThruImage_tA' :
    Abelian.factorThruImage X.α.asHom ≫ t.tA' = t.tA ≫ Abelian.factorThruImage Y.α.asHom := by
  exact factorThruImage_comp_eq_of_comp_ι t.comm_α t.tA'_ι

/-- `t_E' : Ker d / Im d ⟶ Ker d / Im d`, the morphism induced by `t_E` on homology. An `abbrev`
(load-bearing) so that `ShortComplex.homologyπ_naturality` fires on it. -/
noncomputable abbrev Hom.tE' : X.dComplex.homology ⟶ Y.dComplex.homology :=
  ShortComplex.homologyMap t.dHom

/-- `t_E` on cycles is compatible with the cycle `g` of the two couples. -/
@[reassoc]
lemma Hom.liftCycles_g_cyclesMap :
    X.dComplex.liftCycles X.g X.g_dComplex_g ≫ ShortComplex.cyclesMap t.dHom =
      t.tA ≫ Y.dComplex.liftCycles Y.g Y.g_dComplex_g := by
  rw [← cancel_mono Y.dComplex.iCycles, assoc, ShortComplex.cyclesMap_i,
    ShortComplex.liftCycles_i_assoc, Hom.dHom_τ₂, t.comm_g, assoc, ShortComplex.liftCycles_i]

/-- The derived morphism `(t_A', t_E') : X' ⟶ Y'` of derived exact couples. -/
noncomputable def Hom.derived : X.derived ⟶ Y.derived where
  tA := t.tA'
  tE := t.tE'
  comm_α := by
    rw [← cancel_mono (Abelian.image.ι Y.α.asHom), ← cancel_epi (Abelian.factorThruImage X.α.asHom)]
    simp [t.comm_α_assoc]
  comm_f := by
    rw [← cancel_mono (Abelian.image.ι Y.α.asHom), ← cancel_epi X.dComplex.homologyπ]
    simp [assoc, homologyπ_f'_ι_assoc, tA'_ι, Hom.tE',
      ShortComplex.homologyπ_naturality_assoc, homologyπ_f'_ι, ShortComplex.cyclesMap_i_assoc,
      Hom.dHom_τ₂, t.comm_f]
  comm_g := by
    rw [← cancel_epi (Abelian.factorThruImage X.α.asHom)]
    simp [factorThruImage_g'_assoc, Hom.tE', ShortComplex.homologyπ_naturality,
      factorThruImage_tA'_assoc, factorThruImage_g', ShortComplex.comp_liftCycles_assoc]

/-- The `A`-component of the derived morphism is `t_A'`. -/
@[simp] lemma Hom.derived_tA : t.derived.tA = t.tA' := rfl

/-- The `E`-component of the derived morphism is `t_E'`. -/
@[simp] lemma Hom.derived_tE : t.derived.tE = t.tE' := rfl

/-- `t_A'` of the identity is the identity. -/
lemma Hom.tA'_id (X : ExactCouple C) : Hom.tA' (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (Abelian.image.ι X.α.asHom), tA'_ι, id_tA, comp_id, id_comp]

/-- `t_A'` is compatible with composition. -/
lemma Hom.tA'_comp {Z : ExactCouple C} (s : Y ⟶ Z) : Hom.tA' (t ≫ s) = t.tA' ≫ s.tA' := by
  rw [← cancel_mono (Abelian.image.ι Z.α.asHom), tA'_ι, comp_tA, assoc, tA'_ι, tA'_ι_assoc]

/-- The derived morphism of the identity is the identity. -/
@[simp]
lemma derived_id (X : ExactCouple C) : Hom.derived (𝟙 X) = 𝟙 X.derived := by
  ext
  · rw [Hom.derived_tA, Hom.tA'_id, id_tA]
  · rw [Hom.derived_tE, id_tE]
    dsimp only [Hom.tE']
    rw [Hom.dHom_id, ShortComplex.homologyMap_id]

/-- The derived morphism is compatible with composition. -/
@[simp]
lemma derived_comp {Z : ExactCouple C} (s : Y ⟶ Z) :
    Hom.derived (t ≫ s) = t.derived ≫ s.derived := by
  ext
  · rw [Hom.derived_tA, Hom.tA'_comp, comp_tA, Hom.derived_tA, Hom.derived_tA]
  · rw [Hom.derived_tE, comp_tE, Hom.derived_tE, Hom.derived_tE]
    dsimp only [Hom.tE']
    rw [Hom.dHom_comp, ShortComplex.homologyMap_comp]

end Hom

/-- The derived couple as an endofunctor of the category of exact couples. `implicit_reducible`
so that `derivedFunctor.obj X` unfolds to `X.derived` at implicit transparency and the `simps`
lemma `derivedFunctor_map` is type-correct. -/
@[implicit_reducible, simps obj map]
noncomputable def derivedFunctor : ExactCouple C ⥤ ExactCouple C where
  obj := derived
  map := Hom.derived
  map_id := derived_id
  map_comp := fun t s ↦ derived_comp t s

end CategoryTheory.ExactCouple
