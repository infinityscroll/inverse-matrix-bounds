import DoubleSeed

/-! Unconditional binary examples, including an infinite family indexed by k. -/
namespace Cyclic.Bin
open Matrix
variable {m : ℕ}

def Supports (A : Mat m) := ∀ i j, |A i j| = if i = j then 0 else 1

theorem norm_twin (A : Mat m) (h : Supports A) (i j : Two m) :
    |join (twin A) i j| = if slot i = slot j then 0 else 1 := by
  rw [←loc_sep,←loc_sep j,join,submatrix_apply]
  cases separate i <;> cases separate j <;> simp [loc,twin] <;> apply h

theorem norm_ripple (i j : Two m) :
    |join (ripple m) i j| = if slot i = slot j then 1 else 0 := by
  rw [←loc_sep,←loc_sep j,join,submatrix_apply]
  cases separate i <;> cases separate j <;> simp [loc,ripple,one_apply,abs_ite]

theorem norm_swap (i j : Two m) :
    |(1 : Mat (2*m+1)) i j| + |join (swap m) i j| = if slot i = slot j then 1 else 0 := by
  rw [←loc_sep,←loc_sep j,←join_one (m := m),join,join,submatrix_apply,submatrix_apply]
  cases separate i <;> cases separate j <;> simp [loc,swap,one_apply,abs_ite]

theorem covers (A : Mat m) (h : Supports A) : Covers (design A) where
  tl := by
    intro i j
    dsimp only [design]
    rw [add_right_comm,norm_swap,norm_twin _ h]
    split <;> simp
  br := by
    intro i j
    dsimp only [design]
    rw [add_right_comm,norm_swap,norm_twin _ h]
    split <;> simp
  tr := by
    intro i j
    dsimp only [design]
    rw [norm_twin _ h,norm_ripple]
    simp only [eq_comm (a := slot j) (b := slot i)]
    split <;> simp
  bl := by
    intro i j
    dsimp only [design]
    rw [norm_twin _ h,norm_ripple]
    simp only [eq_comm (a := slot j) (b := slot (advance i)),match_slots]
    split <;> simp

theorem conference (A : Mat m) (hg : Aᵀ * A = (m:ℤ) • (1 : Mat m)) (h : Supports A) :
    Witness (8*(m+1)+6) ((2*(m:ℤ))^(4*(m+1))-1) := by
  have e := binary (identities A hg) (covers A h)
  change Witness (4*(2*m+1+1)+6) (((2*(m:ℤ))^2)^(2*m+1+1)-1) at e
  rw [←pow_mul,show 4*(2*m+1+1)+6 = 8*(m+1)+6 by omega,
      show 2*(2*m+1+1) = 4*(m+1) by omega] at e
  exact e

theorem binary_powers (k : ℕ) :
    Witness (8*2^k+6) ((2*((2:ℤ)^k-1))^(4*2^k)-1) := by
  obtain ⟨m,hm,A,hA⟩ := seeds k
  have ha : Supports A := by
    intro i j
    by_cases he : i = j
    · simp [he,hA.diag]
    rcases hA.off i j he with h|h <;> simp [h,he]
  have ht := conference A hA.gram ha
  have he : (m : ℤ) = (2:ℤ)^k - 1 := by
    have he' : (m : ℤ)+1 = (2:ℤ)^k := by exact_mod_cast hm
    omega
  rw [hm,he] at ht
  exact ht

theorem binary_262 : Witness 262 (62^128-1) := binary_powers 5

#print axioms conference
#print axioms binary_powers
#print axioms binary_262
end Cyclic.Bin
