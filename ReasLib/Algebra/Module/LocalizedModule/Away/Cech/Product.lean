/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Augment
public import ReasLib.Algebra.Module.LocalizedModule.Away.Map

/-!
# Product Cech complexes of principal module localizations

This file constructs the product-indexed Cech cochain complex associated to a finite family of
principal localizations. Its terms are indexed by ordered tuples, and its differentials are the
alternating sums of the restriction maps obtained by deleting one tuple coordinate.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace LocalizedModule.Away.Cech.Product

variable {R : Type u} [CommRing R]
variable {r : ℕ}

/-- The product of the entries of `f` selected by an ordered finite tuple. -/
def denominator (f : Fin r → R) {n : ℕ} (i : Fin n → Fin r) : R :=
  ∏ j, f (i j)

/-- The denominator attached to the tuple obtained by deleting one coordinate divides the
denominator of the original tuple. -/
theorem denominator_delete_dvd (f : Fin r → R) (p : ℕ)
    (i : Fin (p + 2) → Fin r) (k : Fin (p + 2)) :
    denominator f (fun j ↦ i (k.succAbove j)) ∣ denominator f i := by
  refine ⟨f (i k), ?_⟩
  rw [denominator, denominator, Fin.prod_univ_succAbove]
  exact mul_comm _ _

/-- The degree-`p` product of the module localizations indexed by ordered `(p + 1)`-tuples. -/
def term (f : Fin r → R) (M : Type (max u v)) [AddCommGroup M] [Module R M]
    (p : ℕ) : ModuleCat.{max u v} R :=
  ModuleCat.of R
    (∀ i : Fin (p + 1) → Fin r, LocalizedModule.Away (denominator f i) M)

/-- The Cech coface obtained by deleting one tuple coordinate and restricting along the resulting
divisibility of principal denominators. -/
noncomputable def coface (f : Fin r → R) (M : Type (max u v))
    [AddCommGroup M] [Module R M] (p : ℕ) (k : Fin (p + 2)) :
    term f M p ⟶ term f M (p + 1) :=
  ModuleCat.ofHom (LinearMap.pi fun i ↦
    (LocalizedModule.Away.mapOfDvd
      (denominator f (fun j ↦ i (k.succAbove j))) (denominator f i)
      (denominator_delete_dvd f p i k)).comp
        (LinearMap.proj (fun j ↦ i (k.succAbove j))))

/-- The alternating sum of the Cech cofaces in degree `p`. -/
noncomputable def differential (f : Fin r → R) (M : Type (max u v))
    [AddCommGroup M] [Module R M] (p : ℕ) :
    term f M p ⟶ term f M (p + 1) :=
  ∑ k : Fin (p + 2), if Even k.val then coface f M p k else -coface f M p k

/-- The canonical map from a module to the product of its one-element principal localizations. -/
noncomputable def augmentationMap (f : Fin r → R) (M : Type (max u v))
    [AddCommGroup M] [Module R M] : ModuleCat.of R M ⟶ term f M 0 :=
  ModuleCat.ofHom (LinearMap.pi fun i ↦
    LocalizedModule.mkLinearMap (Submonoid.powers (denominator f i)) M)

end LocalizedModule.Away.Cech.Product

end
