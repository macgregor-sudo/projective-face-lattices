module

public import ProjectiveFaces.OrderFourExample.StandardModel

/-!
# Checks for the statements about affine copies of `S₄(D)`

The hypotheses of the main statements are satisfiable, the normalizing point is an interior
point, and the family `E` of normalized supporting functionals with two distinct zeros among
the extreme points has members. Degenerate cases: the coefficient map sends `0` to
`0`, and a nonzero Hermitian matrix has nonzero coefficients.
-/

@[expose] public section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets Set Matrix

/-- Non-vacuity, over `ℝ`: an affine copy with full affine hull exists, its normalizing point
is interior, its family is nonempty, and its rank-one members form a copy of `ℝP³`. -/
example : ∃ (N : ℕ) (K : Set (U N)) (C : Coords ℝ 1 N K),
    C.F (cen ℝ (Fin 4)) ∈ interior K ∧ (supportFamily K (C.F (cen ℝ (Fin 4)))).Nonempty ∧
    Nonempty (RP3 ≃ₜ C.Ξ '' rankOneFam ℝ (Fin 4)) := by
  obtain ⟨N, K, hfull, hK⟩ := copy_exists (d := 1) (Or.inl rfl)
  let C := coordsReal hfull hK
  refine ⟨N, K, C, C.cen_interior, ?_, ⟨(C.rankOne_rp3).choose⟩⟩
  rw [C.family_eq]; exact ⟨_, (P₁ : Matrix (Fin 4) (Fin 4) ℝ), P₁_mem, rfl⟩

/-- Non-vacuity, over `ℂ`: the affine dimension is `15` and the family is not an embedded `C¹`
submanifold of dimension `8`. -/
example : ∃ (N : ℕ) (K : Set (U N)) (C : Coords ℂ 2 N K),
    adim K = 15 ∧ ¬ Embedded 1 (supportFamily K (C.F (cen ℂ (Fin 4)))) 8 := by
  obtain ⟨N, K, hfull, hK⟩ := copy_exists (d := 2) (Or.inr rfl)
  exact ⟨N, K, coordsComplex hfull hK, adim_complex hK,
    (coordsComplex hfull hK).family_not_embedded le_rfl 8⟩

/-- The degenerate case is excluded: `Ξ` is not the zero map on Hermitian matrices. -/
example {N : ℕ} {K : Set (U N)} (C : Coords ℝ 1 N K) : C.Ξ (1 : Matrix (Fin 4) (Fin 4) ℝ) ≠ 0 :=
  fun h => one_ne_zero (C.Ξ_injOn isHermitian_one h)

end ProjectiveFaces.OrderFourExample
