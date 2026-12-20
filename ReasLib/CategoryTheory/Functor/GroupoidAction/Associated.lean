/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.GroupoidAction.Transitivity
public import ReasLib.AlgebraicTopology.Groupoid.OrbitCovering
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Associated actions of a groupoid

An action of the vertex group `End b` on a type `S` extends to a functor from the
groupoid to types. Its fiber at `x` is the quotient of `(b ⟶ x) × S` by the
diagonal vertex group action. Transport is induced by postcomposition on the arrow
component, and equivariant maps on `S` induce natural transformations.

The fiber at `b` is equivariantly equivalent to `S` by sending the class of
`(γ, s)` to `γ • s`. For a connected groupoid the associated construction
preserves transitivity and reconstructs any action from its fiber at `b` with
the induced vertex group action.
-/

public section

universe u v w

namespace CategoryTheory

variable {B : Type u} [Groupoid.{v} B]

variable (b : B)

variable (S T : Type v) [MulAction (End b) S] [MulAction (End b) T]

/-- The fiber over `x` associated to a `π(B,b)`-set is the orbit quotient of pairs
`(b ⟶ x, s)` for the diagonal action of `π(B,b)`. -/
abbrev associatedActionObj (x : B) : Type v :=
  MulAction.orbitRel.Quotient (End b) ((b ⟶ x) × S)

/-- Transport in the associated `B`-action is induced by postcomposition on the arrow component. -/
@[expose] def associatedActionMap {x y : B} (f : x ⟶ y) :
    associatedActionObj b S x → associatedActionObj b S y :=
  Quotient.map' (fun p : (b ⟶ x) × S ↦ (p.1 ≫ f, p.2)) <| by
    intro p q hp
    rw [MulAction.orbitRel_apply] at hp ⊢
    rcases hp with ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    ext
    · change (g⁻¹).asHom ≫ (q.1 ≫ f) = ((g⁻¹).asHom ≫ q.1) ≫ f
      simp [Category.assoc]
    · rfl

/-- The `B`-action associated to a `π(B,b)`-set by the standard twisted-product construction. -/
@[expose] def associatedAction : B ⥤ Type v where
  obj := associatedActionObj b S
  map f := TypeCat.ofHom (associatedActionMap b S f)
  map_id x := by
    ext q
    refine Quotient.inductionOn' q ?_
    intro p
    change Quotient.mk'' (p.1 ≫ 𝟙 x, p.2) = Quotient.mk'' p
    simp
  map_comp f g := by
    ext q
    refine Quotient.inductionOn' q ?_
    intro p
    change Quotient.mk'' (p.1 ≫ (f ≫ g), p.2) = Quotient.mk'' ((p.1 ≫ f) ≫ g, p.2)
    simp [Category.assoc]

/-- A `π(B,b)`-equivariant map induces a natural transformation of the associated `B`-actions. -/
@[expose] def associatedActionHom {S T : Type v} [MulAction (End b) S] [MulAction (End b) T]
    (φ : S →[End b] T) :
    associatedAction b S ⟶ associatedAction b T where
  app x := TypeCat.ofHom <| Quotient.map' (fun p : (b ⟶ x) × S ↦ (p.1, φ p.2)) <| by
      intro p q hp
      rw [MulAction.orbitRel_apply] at hp ⊢
      rcases hp with ⟨g, rfl⟩
      refine ⟨g, ?_⟩
      ext
      · rfl
      · simp
  naturality {x} {y} f := by
    ext q
    refine Quotient.inductionOn' q ?_
    intro p
    rfl

variable {S}

/-- Evaluation sends a pair `(γ, s)` over the base object to `γ • s`. -/
private abbrev associatedAction_base_eval
    (b : B) (S : Type v) [MulAction (End b) S] (p : (b ⟶ b) × S) : S :=
  End.of p.1 • p.2

/-- Evaluation is constant on diagonal orbits over the base object. -/
private theorem associatedAction_base_map_wellDefined
    (b : B) (S : Type v) [MulAction (End b) S] :
    ∀ p q : (b ⟶ b) × S,
      MulAction.orbitRel (End b) ((b ⟶ b) × S) p q →
        associatedAction_base_eval b S p = associatedAction_base_eval b S q := by
  intro p q hp
  rw [MulAction.orbitRel_apply] at hp
  rcases hp with ⟨g, rfl⟩
  -- The diagonal orbit relation exactly preserves the evaluated point `γ • s`.
  change (End.of q.1 * g⁻¹) • (g • q.2) = End.of q.1 • q.2
  rw [mul_smul, inv_smul_smul]

/-- The base fiber of the associated action maps to the original
`π(B,b)`-set by evaluation. -/
private noncomputable def associatedAction_base_map
    (b : B) (S : Type v) [MulAction (End b) S] :
    associatedActionObj b S b → S :=
  _root_.Quotient.lift (associatedAction_base_eval b S)
    (associatedAction_base_map_wellDefined b S)

/-- The base fiber of the associated action is equivalent to the original `π(B,b)`-set.
The forward map evaluates `[γ, s]` as `γ • s`, and the inverse sends `s` to `[𝟙 b, s]`. -/
noncomputable def associatedActionBaseEquiv
    (b : B) (S : Type v) [MulAction (End b) S] :
    associatedActionObj b S b ≃ S where
  toFun := associatedAction_base_map b S
  invFun s := Quotient.mk'' (𝟙 b, s)
  left_inv q := by
    -- Normalize a representative to an identity-arrow class at its evaluated point.
    refine Quotient.inductionOn' q ?_
    intro p
    change Quotient.mk'' (𝟙 b, associatedAction_base_eval b S p) = Quotient.mk'' p
    apply _root_.Quotient.sound
    change MulAction.orbitRel (End b) ((b ⟶ b) × S) (𝟙 b, associatedAction_base_eval b S p) p
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm]
    refine ⟨(End.of p.1)⁻¹, ?_⟩
    ext
    · change (((End.of p.1)⁻¹)⁻¹).asHom ≫ 𝟙 b = p.1
      simp only [inv_inv, Category.comp_id]
    · exact inv_smul_smul (End.of p.1) p.2
  right_inv s := by
    change (1 : End b) • s = s
    exact one_smul (End b) s

/-- Evaluating a base-fiber representative `(γ, s)` gives `γ • s`. -/
@[simp] theorem associatedActionBaseEquiv_mk
    (b : B) (S : Type v) [MulAction (End b) S] (γ : End b) (s : S) :
    associatedActionBaseEquiv b S (Quotient.mk'' (γ.asHom, s)) = γ • s := by
  unfold associatedActionBaseEquiv
  rfl

/-- The base-fiber equivalence intertwines the direct `End b`-action on
the associated action with the original action on `S`. -/
theorem associatedActionBaseEquiv_map
    (b : B) (S : Type v) [MulAction (End b) S] (g : End b)
    (q : associatedActionObj b S b) :
    associatedActionBaseEquiv b S ((associatedAction b S).map g.asHom q) =
      g • associatedActionBaseEquiv b S q := by
  -- Compare both sides on representatives of the quotient.
  refine Quotient.inductionOn' q ?_
  intro p
  change End.of (p.1 ≫ g.asHom) • p.2 = g • (End.of p.1 • p.2)
  exact (smul_smul g (End.of p.1) p.2).symm

/-- The inverse base-fiber equivalence sends a point of the base fiber
to the identity-arrow class representing it. -/
@[simp] theorem associatedActionBaseEquiv_symm_apply
    (b : B) (S : Type v) [MulAction (End b) S] (s : S) :
    (associatedActionBaseEquiv b S).symm s = Quotient.mk'' (𝟙 b, s) := by
  unfold associatedActionBaseEquiv
  rfl

/-- Transport in an associated action sends `[p, s]` to `[p ≫ f, s]`. -/
@[simp] theorem associatedAction_map_mk (b : B) (S : Type v) [MulAction (End b) S]
    {x y : B} (f : x ⟶ y) (p : b ⟶ x) (s : S) :
    (associatedAction b S).map f (Quotient.mk'' (p, s)) = Quotient.mk'' (p ≫ f, s) :=
  rfl

/-- The map induced by an equivariant map `φ` sends `[p, s]` to `[p, φ s]`. -/
@[simp] theorem associatedActionHom_app_mk (b : B) {S T : Type v}
    [MulAction (End b) S] [MulAction (End b) T] (φ : S →[End b] T)
    (x : B) (p : b ⟶ x) (s : S) :
    (associatedActionHom b φ).app x (Quotient.mk'' (p, s)) = Quotient.mk'' (p, φ s) :=
  rfl

/-- The associated `B`-action of a transitive `π(B,b)`-set is transitive when `B` is
connected. -/
-- Proof sketch: use connectedness of `B` to move any point of a fiber to the base object `b`,
-- reduce there to the original `π(B,b)`-action, and transport both a chosen point and the orbit
-- relation back to the target fiber.
theorem associatedAction_isTransitive [IsConnected B]
    (hS : MulAction.IsTransitive (End b) S) :
    Functor.IsTransitive (associatedAction b S) := by
  apply (Functor.isTransitive_iff_forall_vertexGroupMulAction_isTransitive
    (associatedAction b S)).mpr
  apply Functor.forall_vertexGroupMulAction_isTransitive_of_isConnected (associatedAction b S) b
  exact @MulAction.IsTransitive.of_mulEquiv (End b) _ (End b) _ S
    _ ((associatedAction b S).obj b) (Functor.vertexGroupMulAction (associatedAction b S) b)
    (MulEquiv.refl _) (associatedActionBaseEquiv b S).symm
    (fun g s => (associatedActionBaseEquiv b S).injective (by
      change associatedActionBaseEquiv b S ((associatedActionBaseEquiv b S).symm (g • s)) =
        associatedActionBaseEquiv b S ((associatedAction b S).map g.asHom
          ((associatedActionBaseEquiv b S).symm s))
      rw [associatedActionBaseEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply])) hS

/-- Normalizing a representative with a chosen path leaves its orbit
class unchanged. -/
private theorem associatedAction_chosen_path_class_eq
    (T : B ⥤ Type v) (a : ∀ x : B, b ⟶ x) {x : B} (f : b ⟶ x) (s : T.obj b) :
    (Quotient.mk'' (a x, T.map (inv (a x)) (T.map f s)) :
      (@associatedAction B _ b (T.obj b) (Functor.vertexGroupMulAction T b)).obj x) =
      Quotient.mk'' (f, s) := by
  -- Compare the two representatives by the loop sending `a x` back to `f`.
  apply _root_.Quotient.sound
  let diagonal := @Prod.mulAction (End b) (b ⟶ x) (T.obj b) _
    inferInstance (Functor.vertexGroupMulAction T b)
  change @MulAction.orbitRel (End b) ((b ⟶ x) × T.obj b) _ diagonal
    (a x, T.map (inv (a x)) (T.map f s)) (f, s)
  rw [@MulAction.orbitRel_apply (End b) _ _ diagonal]
  refine ⟨End.of (f ≫ inv (a x)), ?_⟩
  ext
  · change Groupoid.inv (f ≫ inv (a x)) ≫ f = a x
    rw [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  · exact T.map_comp_apply f (inv (a x)) s

/-- Over a connected base groupoid, an action is reconstructed from its
base fiber and the corresponding `π(B,b)`-action. -/
noncomputable def associatedActionVertexGroupIso
    (b : B) [IsConnected B] (T : B ⥤ Type v) :
    @associatedAction B _ b (T.obj b) (Functor.vertexGroupMulAction T b) ≅ T := by
  classical
  let source := @associatedAction B _ b (T.obj b) (Functor.vertexGroupMulAction T b)
  let a : ∀ x : B, b ⟶ x := fun x ↦
    Classical.choice (CategoryTheory.nonempty_hom_of_preconnected_groupoid b x)
  let forward : source ⟶ T :=
    { app := fun x ↦ TypeCat.ofHom <|
        _root_.Quotient.lift
          (fun p : (b ⟶ x) × T.obj b ↦ T.map p.1 p.2)
          (by
            intro p q hp
            let diagonal := @Prod.mulAction (End b) (b ⟶ x) (T.obj b) _
              inferInstance (Functor.vertexGroupMulAction T b)
            change @MulAction.orbitRel (End b) ((b ⟶ x) × T.obj b) _ diagonal p q at hp
            rw [@MulAction.orbitRel_apply (End b) _ _ diagonal] at hp
            rcases hp with ⟨g, rfl⟩
            -- Orbit-related representatives map to the same point after functorial transport.
            change T.map ((g⁻¹).asHom ≫ q.1) (T.map g.asHom q.2) = T.map q.1 q.2
            rw [← T.map_comp_apply, ← Category.assoc]
            change T.map ((g.asHom ≫ Groupoid.inv g.asHom) ≫ q.1) q.2 = _
            rw [Groupoid.comp_inv, Category.id_comp])
      naturality := by
        intro x y f
        apply ConcreteCategory.hom_ext
        intro q
        refine Quotient.inductionOn' q ?_
        intro p
        -- Naturality is exactly compatibility of `T.map` with composition.
        change T.map (p.1 ≫ f) p.2 = T.map f (T.map p.1 p.2)
        exact T.map_comp_apply p.1 f p.2 }
  let inverse : T ⟶ source :=
    { app := fun x ↦ TypeCat.ofHom fun t ↦ Quotient.mk'' (a x, T.map (inv (a x)) t)
      naturality := by
        intro x y f
        apply ConcreteCategory.hom_ext
        intro t
        -- Normalize the orbit class using the chosen paths.
        change (Quotient.mk'' (a y, T.map (inv (a y)) (T.map f t)) : source.obj y) =
          Quotient.mk'' (a x ≫ f, T.map (inv (a x)) t)
        have hx : T.map (a x) (T.map (inv (a x)) t) = t := by
          rw [← T.map_comp_apply, IsIso.inv_hom_id, T.map_id, types_id_apply]
        simpa only [T.map_comp_apply, hx] using
          associatedAction_chosen_path_class_eq (b := b) (T := T) a
            (f := a x ≫ f) (s := T.map (inv (a x)) t) }
  refine
    { hom := forward
      inv := inverse
      hom_inv_id := by
        ext x q
        refine Quotient.inductionOn' q ?_
        intro p
        -- The normalization lemma recovers the original orbit class representative.
        exact associatedAction_chosen_path_class_eq (b := b) (T := T) a (f := p.1) (s := p.2)
      inv_hom_id := by
        ext x t
        -- The chosen inverse path cancels immediately under `T.map`.
        change T.map (a x) (T.map (inv (a x)) t) = t
        rw [← T.map_comp_apply, IsIso.inv_hom_id, T.map_id, types_id_apply] }

/-- The reconstruction isomorphism sends the class of `(f, s)` to `T.map f s`. -/
@[simp] theorem associatedActionVertexGroupIso_hom_app_mk
    (b : B) [IsConnected B] (T : B ⥤ Type v) (x : B) (f : b ⟶ x) (s : T.obj b) :
    (associatedActionVertexGroupIso b T).hom.app x (Quotient.mk'' (f, s)) = T.map f s := by
  unfold associatedActionVertexGroupIso
  rfl

end CategoryTheory

end
