import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Matrix MeasureTheory

/-- The real subspace of traceless skew-Hermitian matrices. -/
noncomputable def jiaCapelSu (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X ∧ Matrix.trace X = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    constructor
    · simp [hX.1, hY.1, add_comm]
    · simp [hX.2, hY.2]
  smul_mem' := by
    intro r X hX
    constructor
    · simp [Matrix.conjTranspose_smul, hX.1]
    · simp [hX.2]

/-- The real span of right-nested commutators with exactly the given number of letters. -/
noncomputable def jiaCapelLayer {n : ℕ} (S : Finset (Matrix (Fin n) (Fin n) ℂ)) :
    ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)
  | 0 => ⊥
  | 1 => Submodule.span ℝ (S : Set (Matrix (Fin n) (Fin n) ℂ))
  | k + 2 => Submodule.span ℝ {Z | ∃ X ∈ S, ∃ Y ∈ jiaCapelLayer S (k + 1), Z = ⁅X, Y⁆}

/-- The least positive length at which the cumulative layers span `jiaCapelSu n`. -/
noncomputable def jiaCapelLieLength (n : ℕ) (S : Finset (Matrix (Fin n) (Fin n) ℂ)) : ℕ :=
  sInf {l | 1 ≤ l ∧ (⨆ k ∈ Finset.Icc 1 l, jiaCapelLayer S k) = jiaCapelSu n}

/-- Convert real basis coordinates into a tuple of matrices in `jiaCapelSu n`. -/
noncomputable def jiaCapelCoordinateMap (g n : ℕ)
    (x : Fin g → Fin (Module.finrank ℝ (jiaCapelSu n)) → ℝ) :
    Fin g → Matrix (Fin n) (Fin n) ℂ :=
  fun j => (((Module.finBasis ℝ (jiaCapelSu n))).equivFun.symm (x j)).val

/-- Coordinate Lebesgue measure on tuples in `jiaCapelSu n`. -/
noncomputable def jiaCapelTupleMeasure (g n : ℕ) : Measure (Fin g → Fin n → Fin n → ℂ) :=
  Measure.map (show (Fin g → Fin (Module.finrank ℝ (jiaCapelSu n)) → ℝ) →
    (Fin g → Fin n → Fin n → ℂ) from jiaCapelCoordinateMap g n) volume

/-- Jia and Capel, Conjecture 6 in arXiv:2301.08241v3. -/
def wishpool_target_prop : Prop :=
  ∀ g ≥ 2, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ), n ≥ 2 →
    ∀ᵐ (S : Fin g → Fin n → Fin n → ℂ) ∂(jiaCapelTupleMeasure g n),
      c * Real.log n ≤ (jiaCapelLieLength n (Finset.univ.image S) : ℝ) ∧
      (jiaCapelLieLength n (Finset.univ.image S) : ℝ) ≤ C * Real.log n
