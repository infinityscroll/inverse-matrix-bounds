import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Matrix

/-! A unit right hand side in one extra equation closes an integer path. -/
namespace Cyclic

variable {n : ℕ}

/-- Work backwards along the path, prescribing its initial value. -/
def path (b k : ℤ) (F : Fin (n+1) → ℤ) (i : Fin (n+1)) : ℤ :=
  Fin.reverseInduction (motive := fun _ => ℤ) k
    (fun j z => F j.succ + b * z) i

@[simp] theorem path_last (b k : ℤ) (F : Fin (n+1) → ℤ) :
    path b k F (Fin.last n) = k := by
  simp only [path, Fin.reverseInduction_last]

theorem path_step (b k : ℤ) (F : Fin (n+1) → ℤ) (j : Fin n) :
    path b k F j.castSucc = F j.succ + b * path b k F j.succ := by
  simp only [path, Fin.reverseInduction_castSucc]

theorem path_pow (b : ℤ) (i : Fin (n+1)) :
    path b 1 0 i = b^(n - i.val) := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast i ih =>
    rw [path_step, ih]
    have hs : n - i.castSucc.val = n - i.succ.val + 1 := by
      change n - i.val = n - (i.val + 1) + 1
      omega
    rw [hs, pow_succ']
    simp

/-- Index the cycle by i, with the initial equation at i=0. -/
def sol (b k : ℤ) (F : Fin (n+1) → ℤ) (i : Fin (n+1)) : ℤ :=
  Fin.cases (motive := fun _ => ℤ) k (fun j => path b k F j.castSucc) i

@[simp] theorem sol_zero (b k : ℤ) (F : Fin (n+1) → ℤ) :
    sol b k F 0 = k := by
  simp [sol]

@[simp] theorem sol_succ (b k : ℤ) (F : Fin (n+1) → ℤ) (j : Fin n) :
    sol b k F j.succ = path b k F j.castSucc := by
  simp [sol]

def advance (i : Fin (n+1)) : Fin (n+1) :=
  Fin.lastCases (motive := fun _ => Fin (n+1)) 0 Fin.succ i

theorem sol_advance (b k : ℤ) (F : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    sol b k F (advance i) = path b k F i := by
  induction i using Fin.lastCases with
  | last => simp [advance]
  | cast i => simp [advance]

theorem sol_spec (b k : ℤ) (F : Fin (n+1) → ℤ) :
    ∃ (v : Fin (n+1) → ℤ) (t : ℤ), v 0 = k ∧
      (∀ i, v i = F i + b * v (advance i) - (Pi.single 0 t : Fin (n+1) → ℤ) i) ∧
      (F = 0 → k = 1 → t = b^(n+1)-1) := by
  refine ⟨sol b k F, F 0 + b * path b k F 0 - k, sol_zero .., ?_, ?_⟩
  · intro i
    rw [sol_advance]
    induction i using Fin.cases with
    | zero => rw [sol_zero, Pi.single_eq_same]; ring
    | succ j =>
      rw [sol_succ, path_step, Pi.single_eq_of_ne (Fin.succ_ne_zero j), sub_zero]
  · rintro rfl rfl
    rw [path_pow, pow_succ' b n]
    simp

end Cyclic
