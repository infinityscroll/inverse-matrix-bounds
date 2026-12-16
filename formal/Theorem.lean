import Skew

/-! Main statements in ordinary finite indexing, including one numerical case. -/
namespace Cyclic
open Matrix

def Witness (n : ℕ) (r c : ℤ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ,
     (∀ i j, |A i j| ≤ r) ∧ |A.det| = 1 ∧ ∃ i, A⁻¹ i i = c

theorem weighing {I : Type} [DecidableEq I] [Fintype I]
    (m : ℕ) (hcard : Fintype.card I = m+1)
    (A : Matrix I I ℤ) (D r : ℤ) (hr : 1 ≤ r)
    (hg : Aᵀ * A = D • (1 : Matrix I I ℤ))
    (ha : ∀ i j, |A i j| ≤ 1) (hd : ∀ i, A i i = 0) :
    Witness (4*(m+1)+1) r ((4*r^2*D)^(2*(m+1))-1) := by
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let T : Mat m := A.submatrix e e
  have ht : Tᵀ * T = D • (1 : Mat m) := by
    unfold T
    rw [transpose_submatrix,submatrix_mul_equiv,hg]
    change D • ((1 : Matrix I I ℤ).submatrix e e) = _
    rw [submatrix_one_equiv]
  have ha' : ∀ i j, ternary (T i j) := by
    intro i j
    have h := abs_le.mp (ha (e i) (e j))
    change ternary (A (e i) (e j))
    unfold ternary
    omega
  obtain ⟨hc,hB,hU,hi⟩ := interlaced T D r hr ht ha' (fun i => hd (e i))
  let f := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(square r (lace T)).submatrix f f, fun i j => hB (f i) (f j),?_, f.symm tip, ?_⟩
  · rw [det_submatrix_equiv_self, hU]
  · rw [inv_submatrix_equiv, submatrix_apply, Equiv.apply_symm_apply, hi]

theorem powers (k : ℕ) (r : ℤ) (hr : 1 ≤ r) :
    Witness (4*2^k+1) r ((4*r^2*((2:ℤ)^k-1))^(2*2^k)-1) := by
  obtain ⟨m,hm,A,hA⟩ := seeds k
  have ha : ∀ i j, |A i j| ≤ 1 := by
    intro i j
    by_cases he : i = j
    · simp [he,hA.diag]
    rcases hA.off i j he with h | h <;> simp [h]
  have ht := weighing (I := Fin (m+1)) m (Fintype.card_fin _) A m r hr hA.gram ha hA.diag
  have he : (m : ℤ) = (2:ℤ)^k - 1 := by
    have he' : (m : ℤ)+1 = (2:ℤ)^k := by exact_mod_cast hm
    omega
  rw [hm, he] at ht
  exact ht

theorem ternary_257 : Witness 257 1 (252^128-1) := by
  have h := powers 6 1 (le_refl _)
  exact h

#print axioms weighing
#print axioms powers
#print axioms ternary_257
end Cyclic
