/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.SmallHoms
public import Mathlib.CategoryTheory.Sites.Plus

/-!
# Local-arrow sections on an actual small local site

The separated stage already has original-universe Hom types. A local-arrow
representative gives a compatible family of those actual arrows after taking
the pullback covering sieve on a small local site.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uX vX w

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

/-- The separated cleavage retains the original lift objects, arrows and factors. -/
def separatedCleavage : (Separated.projection J p χ).Cleavage where
  lift {a V} f :=
    let l := χ.lift (x := (a : Separated J p χ).obj) f
    { source := (Separated.ofOriginal J p χ).obj l.source
      hom := (Separated.ofOriginal J p χ).map l.hom
      isStronglyCartesian :=
        @Separated.mapIsStronglyCartesian _ _ _ _ J p χ
          l.source a.obj V (p.obj a.obj) f l.hom l.isStronglyCartesian }

/-- An original object lies in the separated fibre over its actual base. -/
def separatedFiber (a : X) : (Separated.projection J p χ).Fiber (p.obj a) :=
  ⟨(Separated.ofOriginal J p χ).obj a, rfl⟩

/-- The original target's actual chosen restriction, in the separated fibre. -/
def separatedTarget (a b : X) (g : p.obj a ⟶ p.obj b) :
    (Separated.projection J p χ).Fiber (p.obj a) :=
  ⟨(Separated.ofOriginal J p χ).obj
      (χ.reindexLift g (⟨b, rfl⟩ : p.Fiber (p.obj b))).source,
    (χ.reindexLift g (⟨b, rfl⟩ : p.Fiber (p.obj b))).sourceObj⟩

/-- The separated lift has exactly the original lift object after its stored
fibre endpoint equality is eliminated. -/
theorem separatedReindex_obj {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    ((separatedCleavage J p χ).reindexObj f (⟨(Separated.ofOriginal J p χ).obj x.1, x.2⟩ :
      (Separated.projection J p χ).Fiber U)).1 =
      (Separated.ofOriginal J p χ).obj (χ.reindexObj f x).1 := by
  rcases x with ⟨x, rfl⟩
  rfl

variable {D : Type vX} [Category.{vX} D] (K : GrothendieckTopology D)
variable {a b : X} (G : D ⥤ Over (p.obj a)) [G.IsCocontinuous K (J.over (p.obj a))]

/-- Pull back the original representative cover along the actual local-site
functor. The given cocontinuity witness supplies its original covering law. -/
def codeCover (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
    ((Separated.ofOriginal J p χ).obj b)) (d : D) :
    K.Cover d :=
  ⟨((Sieve.overEquiv (G.obj d)).symm
      (φ.cover.pullback (G.obj d).hom : Sieve (G.obj d).left)).functorPullback G,
    G.cover_lift K (J.over (p.obj a))
      (J.overEquiv_symm_mem_over (G.obj d) _ (φ.cover.pullback (G.obj d).hom).2)⟩

/-- The actual slice-map equation identifies the original covering arrow. -/
theorem codeCover_member (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
    ((Separated.ofOriginal J p χ).obj b))
    (d : D) (I : (codeCover J p χ K G φ d).Arrow) :
    φ.cover (G.obj I.Y).hom := by
  have member : φ.cover ((G.map I.f).left ≫ (G.obj d).hom) := I.hf
  exact (Over.w (G.map I.f)) ▸ member

end CategoryTheory.Functor.StackificationConstruction
