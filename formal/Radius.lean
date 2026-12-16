import Square

/-! Prove the entry bounds including both extra borders. -/
namespace Cyclic
open Matrix

variable {n : ℕ} {D r : ℤ} {T : Mat n}

def ternary (x : ℤ) := x = 0 ∨ x = 1 ∨ x = -1

structure Good (D : ℤ) (T : Mat n) : Prop where
  gram : Tᵀ * T = D • (1 : Mat n)
  alphabet : ∀ i j, ternary (T i j)
  diag : ∀ i, T i i = 0
  next : ∀ i, T i (advance i) = 0
  disjoint : ∀ i j, T i j = 0 ∨ T j (advance i) = 0

def Bound (r x : ℤ) := -r ≤ x ∧ x ≤ r

theorem all_four (hr : 1 ≤ r) (h : Good D T) (i j : Idx n) :
    Bound r ((1 + r • T + r • shift T) i j) ∧
    Bound r ((r • shift T - r • T) i j) ∧
    Bound r ((r • T - r • shift T) i j) ∧
    Bound r ((1 - r • T - r • shift T) i j) ∧
    Bound r ((1 + r • T) i j) ∧ Bound r ((-(r • T)) i j) := by
  simp only [Bound, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, shift, of_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true,h.diag,h.next,mul_zero]
    omega
  · rw [if_neg hij]
    rcases h.disjoint i j with h0 | h0
    · rcases h.alphabet j (advance i) with hx | hx | hx <;>
        simp only [hx,h0,mul_zero,mul_one,mul_neg] <;> omega
    · rcases h.alphabet i j with hx | hx | hx <;>
        simp only [hx,h0,mul_zero,mul_one,mul_neg] <;> omega

theorem radius (hr : 1 ≤ r) (h : Good D T) (i j : Board n) :
    Bound r (square r T i j) := by
  rcases i with (i|i) <;> rcases j with (j|j)
  · rcases i with (i|i) <;> rcases j with (j|j)
    · exact (all_four hr h i j).1
    · exact (all_four hr h i j).2.1
    · exact (all_four hr h i j).2.2.1
    · exact (all_four hr h i j).2.2.2.1
  · cases i <;> simp only [square,fromBlocks_apply₁₂,right,of_apply,pair,Sum.elim_inl,
        Sum.elim_inr,Pi.neg_apply,pin,Pi.single_apply,Bound] <;> split <;> omega
  · rcases j with (j|j)
    · exact (all_four hr h 0 j).2.2.2.2.1
    · exact (all_four hr h 0 j).2.2.2.2.2
  · change Bound r 0
    unfold Bound
    omega

theorem integer_matrix (hr : 1 ≤ r) (h : Good D T) :
    Fintype.card (Board n) = 2*(n+1)+1 ∧
    (∀ i j, |square r T i j| ≤ r) ∧
    |(square r T).det| = 1 ∧
    (square r T)⁻¹ tip tip = (4*r^2*D)^(n+1)-1 := by
  refine ⟨?_,fun i j => abs_le.mpr (radius hr h i j),?_,inverse_entry r D T h.gram⟩
  · simp [Board, Side, Idx, two_mul]
  · rcases Int.isUnit_iff.mp (square_det r D T h.gram) with he | he <;> simp [he]

#print axioms integer_matrix
end Cyclic
