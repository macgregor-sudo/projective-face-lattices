module

public import ProjectiveFaces.Parallel.Model
public import ProjectiveFaces.Parallel.Exists
public import ProjectiveFaces.Parallel.Shear
public import ProjectiveFaces.Parallel.Examples

/-!
# The unique field `G` making the second fundamental form parallel

Exports `uniqueShear` (Lemma 7.5: the unique field `G` with `D³f + Λ_B(G) = 0`) and the operator
`Λ_B`, in Lean `shearB` (`Parallel.Shear`); the
model-coordinate algebra is `shear_exists` and `shear_injective`.
-/
