-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Algebra.GenericLieLength

open D5.S3.Quantum.Algebra.GenericLieLengthFiltration

private theorem jiaCapelSu_eq_suSet (n : ℕ) : jiaCapelSu n = suSet n := by
  apply Submodule.ext
  intro X
  rfl

private theorem jiaCapelLayer_eq_layer {n : ℕ}
    (S : Finset (Matrix (Fin n) (Fin n) ℂ)) (k : ℕ) :
    jiaCapelLayer S k = layer S k := by
  induction k with
  | zero => simp only [jiaCapelLayer, layer]
  | succ k ih =>
    cases k with
    | zero => simp only [jiaCapelLayer, layer]
    | succ k => simp only [jiaCapelLayer, layer, ih]

private theorem jiaCapelLieLength_eq_lieLength (n : ℕ)
    (S : Finset (Matrix (Fin n) (Fin n) ℂ)) :
    jiaCapelLieLength n S = lieLength n S := by
  simp only [jiaCapelLieLength, lieLength, jiaCapelLayer_eq_layer, jiaCapelSu_eq_suSet]

private theorem jiaCapelTupleMeasure_eq_suPairMeasure (g n : ℕ) :
    jiaCapelTupleMeasure g n = suPairMeasure g n := by
  unfold jiaCapelTupleMeasure suPairMeasure jiaCapelCoordinateMap suCoordinateMap <;>
    with_unfolding_all rfl

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, D5.S3.Quantum.Algebra.GenericLieLength.claim,
    jiaCapelTupleMeasure_eq_suPairMeasure, jiaCapelLieLength_eq_lieLength]
    using D5.S3.Quantum.Algebra.GenericLieLength.result
