module

public import Mathlib.Order.Preorder.Finite
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints

public section

/-- A facet of `P` is an inclusionwise maximal proper face of `P`. -/
structure is_facet {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop where
  /-- A facet is, in particular, a proper face. -/
  isProper : is_proper_face P F
  /-- Every proper face containing a facet equals that facet. -/
  maximal (G : Set (Fin n → ℝ)) (hG : is_proper_face P G) (hFG : F ⊆ G) : G = F

/-- A face `F` that is maximal under inclusion among the proper faces of `P` is a facet of `P`. -/
def is_facet.ofMaximal {n : ℕ} {P F : Set (Fin n → ℝ)}
    (h : Maximal (is_proper_face P) F) : is_facet P F :=
  ⟨h.prop, fun G hG hFG ↦ (h.eq_of_subset hG hFG).symm⟩

/-- `F` is a facet of `P` exactly when it is proper and every proper face containing it equals it. -/
theorem is_facet_iff {n : ℕ} {P F : Set (Fin n → ℝ)} :
    is_facet P F ↔
      is_proper_face P F ∧
        ∀ G : Set (Fin n → ℝ), is_proper_face P G → F ⊆ G → G = F := by
  constructor
  · intro hF
    exact ⟨hF.isProper, hF.maximal⟩
  · rintro ⟨hF, hmax⟩
    exact ⟨hF, hmax⟩

/-- A facet is, in particular, a proper face. -/
theorem is_facet_to_is_proper_face {n : ℕ} {P F : Set (Fin n → ℝ)}
    (hF : is_facet P F) : is_proper_face P F :=
  hF.isProper

/-- Every proper face containing a facet equals that facet. -/
theorem is_facet_maximal {n : ℕ} {P F G : Set (Fin n → ℝ)}
    (hF : is_facet P F) (hG : is_proper_face P G) (hFG : F ⊆ G) : G = F :=
  hF.maximal G hG hFG

/-- Every proper face of the feasible region of a finite system of linear inequalities is cut out
by making a subset of its rows active. -/
lemma exists_eq_active_constraint_face_of_is_proper_face
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {G : Set (Fin n → ℝ)}
    (hG : is_proper_face (primal_feasible_region A b) G) :
    ∃ I : Set (Fin m), G = active_constraint_face A b I := by
  rcases (is_proper_face_iff.mp hG) with ⟨hG_exposed, hG_nonempty, _⟩
  exact exists_eq_active_constraint_face_of_isExposed A b G hG_exposed hG_nonempty

/-- The proper faces of the feasible region of `A *ᵥ x ≤ b` containing a fixed set form a
finite family. -/
lemma proper_face_supersets_finite
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {F : Set (Fin n → ℝ)} :
    {G : Set (Fin n → ℝ) | is_proper_face (primal_feasible_region A b) G ∧ F ⊆ G}.Finite := by
  classical
  -- Every candidate is realized by some subset of the finitely many defining inequalities.
  refine (Set.finite_range (fun I : Set (Fin m) ↦ active_constraint_face A b I)).subset ?_
  intro G hG
  rcases exists_eq_active_constraint_face_of_is_proper_face hG.1 with ⟨I, hI⟩
  exact ⟨I, hI.symm ▸ rfl⟩

/-- A maximal element among the proper faces of `P` containing `F` is a facet of `P`. -/
lemma maximal_proper_face_superset_is_facet
    {n : ℕ} {P F G : Set (Fin n → ℝ)}
    (hmax : Maximal (fun H : Set (Fin n → ℝ) ↦ is_proper_face P H ∧ F ⊆ H) G) :
    is_facet P G := by
  have hG : is_proper_face P G := hmax.prop.1
  have hFG : F ⊆ G := hmax.prop.2
  refine ⟨hG, ?_⟩
  intro H hH hGH
  -- Any larger proper face containing `G` still contains the seed face `F`, so maximality closes.
  have hH_mem : is_proper_face P H ∧ F ⊆ H := ⟨hH, Set.Subset.trans hFG hGH⟩
  exact (hmax.eq_of_subset hH_mem hGH).symm

/-- Every proper face of a polyhedron `P` is contained in a facet of `P`. -/
theorem exists_is_facet_superset_of_is_proper_face
    {n : ℕ} {P F : Set (Fin n → ℝ)} (hP : is_polyhedron P) (hF : is_proper_face P F) :
    ∃ G : Set (Fin n → ℝ), is_facet P G ∧ F ⊆ G := by
  classical
  rcases (is_polyhedron_iff.mp hP) with ⟨m, A, b, rfl⟩
  let S : Set (Set (Fin n → ℝ)) :=
    {G : Set (Fin n → ℝ) | is_proper_face (primal_feasible_region A b) G ∧ F ⊆ G}
  have hS_finite : S.Finite := by
    -- There are finitely many proper faces containing `F`.
    simpa [S] using (proper_face_supersets_finite (A := A) (b := b) (F := F))
  have hF_mem : F ∈ S := by
    -- The given proper face belongs to the family of its proper-face supersets.
    exact ⟨hF, Set.Subset.refl F⟩
  obtain ⟨G, hFG, hGmax⟩ := hS_finite.exists_le_maximal hF_mem
  refine ⟨G, maximal_proper_face_superset_is_facet hGmax, hFG⟩

/-- A valid inequality for `P` is facet-defining when the face that it
cuts out on `P` is a facet. -/
structure facet_defining_inequality {n : ℕ}
    (P : Set (Fin n → ℝ)) (c : Fin n → ℝ) (δ : ℝ) : Prop where
  /-- A facet-defining inequality is valid on the ambient set. -/
  valid : is_valid_inequality P c δ
  /-- The equality face cut out by a facet-defining inequality is a facet. -/
  facet : is_facet P (face_set P c δ)

/-- A valid inequality on `P` is facet-defining if its equality section is a facet `F` of `P`. -/
def facet_defining_inequality.ofEqFace {n : ℕ} {P F : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {δ : ℝ} (hvalid : is_valid_inequality P c δ)
    (hsection : face_set P c δ = F) (hF : is_facet P F) : facet_defining_inequality P c δ :=
  ⟨hvalid, hsection.symm ▸ hF⟩

/-- An inequality is facet-defining exactly when it is valid on `P` and its equality section
is a facet of `P`. -/
theorem facet_defining_inequality_iff {n : ℕ} {P : Set (Fin n → ℝ)} {c : Fin n → ℝ} {δ : ℝ} :
    facet_defining_inequality P c δ ↔
      is_valid_inequality P c δ ∧ is_facet P (face_set P c δ) := by
  constructor
  · intro h
    exact ⟨h.valid, h.facet⟩
  · rintro ⟨hvalid, hfacet⟩
    exact ⟨hvalid, hfacet⟩

/-- A facet-defining inequality is valid on the ambient set. -/
theorem facet_defining_inequality_valid {n : ℕ} {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {δ : ℝ} (h : facet_defining_inequality P c δ) :
    is_valid_inequality P c δ :=
  h.valid

/-- The equality set of a facet-defining inequality is a facet. -/
theorem facet_defining_inequality_is_facet {n : ℕ} {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {δ : ℝ} (h : facet_defining_inequality P c δ) :
    is_facet P (face_set P c δ) :=
  h.facet
