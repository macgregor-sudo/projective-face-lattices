module

public import ProjectiveFaces.Comparison.Main
public import ProjectiveFaces.ModelFacesN

/-!
# Checks for Corollary 5.3

Non-vacuity of both parts of `projectiveConsequences` on affine copies of `S₃(ℝ)` and `S₄(ℝ)`, and
the identity case of `faceIsoOfAffIso`.
-/

@[expose] public section

namespace ProjectiveFaces.Comparison.Checks

open ProjectiveFacesTargets

/-- Non-vacuity of part (i): an affine copy of `S₃(ℝ)` compared with itself satisfies the
hypotheses. -/
example : ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P)), IsCompact L ∧ Convex ℝ L ∧
    IsProjectiveSpace ℒ ∧ HasProjDim ℒ 2 ∧ Nonempty (Flat ℒ ≃o Face L) ∧ adim L = adim L := by
  obtain ⟨M, L, -, h2, h3, -, P, ℒ, hP, hd, he⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 3) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  exact ⟨M, L, P, ℒ, h2, h3, hP, hd, he, rfl⟩

/-- Non-vacuity of part (ii): an affine copy of `S₄(ℝ)` with `r = 3`. -/
example : ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P)), IsCompact L ∧ Convex ℝ L ∧
    IsProjectiveSpace ℒ ∧ 2 ≤ 3 ∧ HasProjDim ℒ 3 ∧ Nonempty (Flat ℒ ≃o Face L) := by
  obtain ⟨M, L, -, h2, h3, -, P, ℒ, hP, hd, he⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  exact ⟨M, L, P, ℒ, h2, h3, hP, by norm_num, hd, he⟩

/-- The identity affine isomorphism: `faceIsoOfAffIso` applies to every set, the empty one included
(degenerate case). -/
example {N : ℕ} (K : Set (U N)) : Nonempty (Face K ≃o Face K) :=
  faceIsoOfAffIso ⟨AffineMap.id ℝ _, AffineMap.id ℝ _, fun _ h => h, fun _ h => h,
    fun _ _ => rfl, fun _ _ => rfl⟩

end ProjectiveFaces.Comparison.Checks
