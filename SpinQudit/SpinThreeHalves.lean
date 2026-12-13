module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A spin-3/2 binomial code

We formalize the four-level instance of the spin-binomial code in Chiesa et al.,
*Molecular Nanomagnets as Qubits with Embedded Quantum-Error Correction* (2020),
equation (4), DOI 10.1021/acs.jpclett.0c02213.

The result checks the Knill–Laflamme condition for the selected error family.
It does not model the full physical dephasing channel or a recovery circuit.
-/

@[expose] public section

open scoped Matrix

namespace SpinQudit

/-- The basis is ordered by ascending magnetic quantum number, with ℏ = 1. -/
noncomputable def magneticNumber : Fin 4 → ℂ :=
  ![-3 / 2, -1 / 2, 1 / 2, 3 / 2]

/-- The longitudinal spin operator in the magnetic basis. -/
noncomputable def spinZ : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal magneticNumber

/-- The two columns are the orthogonal logical codewords of equation (4). -/
noncomputable def encoding : Matrix (Fin 4) (Fin 2) ℂ :=
  let s : ℂ := (Real.sqrt 3 : ℝ)
  !![0, 1 / 2; s / 2, 0; 0, s / 2; 1 / 2, 0]

/-- Represent a physical operator on the two logical codewords. -/
noncomputable def compress (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  encodingᴴ * A * encoding

/-- Compression of any diagonal operator. Disjoint supports eliminate cross terms. -/
theorem compress_diagonal (w : Fin 4 → ℂ) :
    compress (Matrix.diagonal w) =
      !![(w 3 + 3 * w 1) / 4, 0; 0, (w 0 + 3 * w 2) / 4] := by
  let s : ℂ := (Real.sqrt 3 : ℝ)
  have hs : s ^ 2 = 3 := by
    change ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hstar : (starRingEnd ℂ) s = s := by simp [s]
  ext i j
  unfold compress
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, encoding, ← show s = ((Real.sqrt 3 : ℝ) : ℂ) from rfl,
      hstar, map_div₀, map_ofNat]
  · linear_combination w 1 / 4 * hs
  · linear_combination w 2 / 4 * hs

/-- Exact spin moment compression, in ascending degree. -/
theorem compress_spinZ_pow (n : ℕ) :
    compress (spinZ ^ n) =
      !![((3 / 2 : ℂ) ^ n + 3 * (-1 / 2 : ℂ) ^ n) / 4, 0;
        0, ((-3 / 2 : ℂ) ^ n + 3 * (1 / 2 : ℂ) ^ n) / 4] := by
  rw [spinZ, Matrix.diagonal_pow, compress_diagonal]
  rfl

/-- The encoding preserves the inner product of logical states. -/
theorem encoding_isometry : encodingᴴ * encoding = 1 := by
  have h := compress_spinZ_pow 0
  rw [pow_zero] at h
  simp only [compress, Matrix.mul_one] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

/-- Knill–Laflamme written in the orthonormal logical basis. -/
def KnillLaflamme {α : Type*} (E : α → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ i j, ∃ c : ℂ, compress ((E i)ᴴ * E j) = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Errors of degrees 0 through d-1 in the longitudinal spin operator. -/
noncomputable def powerErrors (d : ℕ) (i : Fin d) : Matrix (Fin 4) (Fin 4) ℂ :=
  spinZ ^ i.val

private theorem spinZ_adjoint : spinZᴴ = spinZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinZ, magneticNumber, Matrix.conjTranspose_apply, Matrix.diagonal_apply, map_div₀]

private theorem powerErrors_product (d : ℕ) (i j : Fin d) :
    (powerErrors d i)ᴴ * powerErrors d j = spinZ ^ (i.val + j.val) := by
  rw [powerErrors, powerErrors, Matrix.conjTranspose_pow, spinZ_adjoint, pow_add]

/-- The spin-3/2 encoding satisfies Knill–Laflamme for I and S_z. -/
theorem knillLaflamme_linear : KnillLaflamme (powerErrors 2) := by
  intro i j
  rw [powerErrors_product, compress_spinZ_pow]
  fin_cases i <;> fin_cases j
  · refine ⟨1, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply]
  · refine ⟨0, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply]
  · refine ⟨0, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply]
  · refine ⟨3 / 4, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply]

/-- The crossed S_z and S_z² errors distinguish the two logical states. -/
theorem cubic_witness :
    compress (spinZ ^ 3) = !![(3 / 4 : ℂ), 0; 0, -3 / 4] := by
  rw [compress_spinZ_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The same encoding fails Knill–Laflamme if S_z² is also included. -/
theorem not_knillLaflamme_quadratic : ¬ KnillLaflamme (powerErrors 3) := by
  intro h
  obtain ⟨c, hc⟩ := h 1 2
  rw [powerErrors_product] at hc
  change compress (spinZ ^ 3) = _ at hc
  rw [cubic_witness] at hc
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hc
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hc
  norm_num [Matrix.one_apply] at h0 h1
  have hne : (3 / 4 : ℂ) ≠ -(3 / 4) := by norm_num
  exact hne (h0.trans h1.symm)

end SpinQudit
