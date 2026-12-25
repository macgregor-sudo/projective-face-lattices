module

public import ProjectiveFaces.Herm.Corner
public import ProjectiveFaces.Herm.Matrix

/-!
# Checks for the Hermitian matrices over the coefficient algebras

Non-vacuity of the main statements on concrete witnesses, and the degenerate cases `n = 0`.
-/

@[expose] public section

namespace ProjectiveFaces.Herm.Checks

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm
open scoped Quaternion

/-- `hermDim` for Hermitian matrices of order three over the octonions: `dim Herm 3 8 = 27`. -/
example : Module.finrank ℝ (hermSub 3 8) = 27 := by
  have := hermDim (n := 3) (d := 8) (by norm_num); omega

/-- `hermDim` at the degenerate size `n = 0` (natural subtraction `0 - 1 = 0`): dimension `0`. -/
example : Module.finrank ℝ (hermSub 0 4) = 0 := by
  have := hermDim (n := 0) (d := 4) (by norm_num); omega

/-- `hermDim` for `2 × 2` real symmetric matrices: dimension `3`. -/
example : Module.finrank ℝ (hermSub 2 1) = 3 := by
  have := hermDim (n := 2) (d := 1) (by norm_num); omega

/-- The unit column `(1, 0)` satisfies the hypotheses of `rankRay` at `d = 8` and of its
idempotent clause. -/
example : Jmap ![cone, 0] ∈ PosCone 2 8 ∧ Jmap ![cone, 0] ∈ Idem 2 8 := by
  have hs : (![cone, 0] : Fin 2 → Coef) ∈ Col 2 8 := fun i => mem_coef_eight _
  have h := rankRay (d := 8) (by norm_num) hs
  refine ⟨h.1, h.2 ?_⟩
  simp [csq, cip_eq]

/-- For the column `(1, 1)` at `d = 1`, positivity (the quadratic-form branch of `PosCone`). -/
example : Jmap ![cone, cone] ∈ PosCone 2 1 := by
  have h1 : cone ∈ coef 1 := (subalgebra (d := 1) (by norm_num)).2.1
  exact (rankRay (d := 1) (by norm_num) (fun i => by fin_cases i <;> simpa using h1)).1

/-- `tracePair` on a nonzero witness: the identity matrix of order one over `ℂ`. -/
example : hinner (matMap matComplex (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (matMap matComplex 1) = 1 := by
  rw [hinner_matMap _ Matrix.isHermitian_one Matrix.isHermitian_one,
    ProjectiveFaces.Assoc.tracePair_apply]
  simpa using ProjectiveFaces.Assoc.re_algebraMap (D := ℂ) 1

/-- The identity of order one over `ℍ` is a state, that is, an element of `St 1 4`. -/
example : matMap matQuat (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) ∈ St 1 4 := by
  rw [matMap_mem_St_iff _ (by norm_num)]
  refine ⟨⟨Matrix.isHermitian_one, fun x => ?_⟩,
    by simpa using ProjectiveFaces.Assoc.re_algebraMap (D := ℍ[ℝ]) 1⟩
  rw [Matrix.one_mulVec]
  exact (ProjectiveFaces.Assoc.re_star_dotProduct_self x).symm ▸
    ProjectiveFaces.Assoc.sqNorm_nonneg x

/-- The equivalence `herm2Equiv` is available for the octonions. -/
noncomputable example : ProjectiveFaces.SpinBasic.Herm2 Octonion ≃ₗ[ℝ] hermSub 2 8 := herm2Equiv embOct

end ProjectiveFaces.Herm.Checks
