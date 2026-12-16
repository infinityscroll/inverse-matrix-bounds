import Interlace

/-!
A recursive supply of skew conference matrices, so the integer
matrix theorem yields unconditional examples of unbounded order.
-/
namespace Cyclic
open Matrix

variable {m : ℕ}

structure SkewSeed (A : Mat m) : Prop where
  gram : Aᵀ * A = (m : ℤ) • (1 : Mat m)
  skew : Aᵀ = -A
  diag : ∀ i, A i i = 0
  off : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1

def liftSkew (A : Mat m) : Matrix (Halves m) (Halves m) ℤ :=
  fromBlocks A (A+1) (A-1) (-A)

theorem lift_skew (A : Mat m) (hs : SkewSeed A) :
    (liftSkew A)ᵀ = -liftSkew A := by
  rw [liftSkew, fromBlocks_transpose, transpose_add, transpose_sub, transpose_neg,
    transpose_one, hs.skew]
  ext i j
  cases i <;> cases j <;> simp <;> ring

theorem lift_gram (A : Mat m) (hs : SkewSeed A) :
    (liftSkew A)ᵀ * liftSkew A = ((2*m+1:ℕ) : ℤ) • (1 : Matrix (Halves m) (Halves m) ℤ) := by
  have hh := hs.gram
  rw [hs.skew, neg_mul] at hh
  have scalar : -(A*A) - A*A + 1 = ((2*m+1:ℕ) : ℤ) • (1 : Mat m) := by
    rw [sub_eq_add_neg,hh]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,two_mul,add_smul,one_smul]
  have h1 : -A*A + -(A+1)*(A-1) = ((2*m+1:ℕ) : ℤ) • (1 : Mat m) := by
    rw [←scalar]
    simp only [neg_mul,mul_sub,add_mul,mul_one,one_mul]
    abel
  have h2 : -A*(A+1) + -(A+1)*(-A) = 0 := by
    simp only [neg_mul,mul_neg,mul_add,add_mul,one_mul,mul_one]
    abel
  have h3 : -(A-1)*A + -(-A)*(A-1) = 0 := by
    simp only [neg_mul,mul_sub,sub_mul,one_mul,mul_one]
    abel
  have h4 : -(A-1)*(A+1) + -(-A)*(-A) = ((2*m+1:ℕ) : ℤ) • (1 : Mat m) := by
    rw [←scalar]
    simp only [neg_mul,mul_neg,mul_add,sub_mul,mul_one,one_mul]
    abel
  rw [lift_skew A hs,liftSkew,fromBlocks_neg,fromBlocks_multiply,h1,h2,h3,h4]
  rw [← fromBlocks_one (l := Idx m) (m := Idx m) (α := ℤ), fromBlocks_smul]
  simp

theorem lift_off (A : Mat m) (hs : SkewSeed A) (i j : Halves m) (hij : i ≠ j) :
    liftSkew A i j = 1 ∨ liftSkew A i j = -1 := by
  rcases i with (i|i) <;> rcases j with (j|j)
  · exact hs.off i j fun he => hij (congrArg Sum.inl he)
  · change (A+1) i j = 1 ∨ (A+1) i j = -1
    by_cases he : i = j
    · simp [he,hs.diag]
    · simpa [Matrix.one_apply,he] using hs.off i j he
  · change (A-1) i j = 1 ∨ (A-1) i j = -1
    by_cases he : i = j
    · simp [he,hs.diag]
    · simpa [Matrix.one_apply,he] using hs.off i j he
  · change (-A) i j = 1 ∨ (-A) i j = -1
    rcases hs.off i j (fun he => hij (congrArg Sum.inr he)) with he|he <;> simp [he]

def bigger (A : Mat m) : Mat (2*m+1) :=
  (liftSkew A).submatrix splitAt splitAt

theorem SkewSeed.grow {A : Mat m} (hs : SkewSeed A) : SkewSeed (bigger A) where
  gram := by
    change ((liftSkew A).submatrix (sep m) (sep m))ᵀ *
      (liftSkew A).submatrix (sep m) (sep m) = _
    rw [transpose_submatrix,submatrix_mul_equiv,lift_gram A hs]
    change ((2*m+1:ℕ) : ℤ) • ((1 : Matrix (Halves m) (Halves m) ℤ).submatrix (sep m) (sep m)) = _
    rw [submatrix_one_equiv]
  skew := by rw [bigger,transpose_submatrix,lift_skew A hs]; rfl
  diag := by
    intro i
    change liftSkew A (splitAt i) (splitAt i) = 0
    cases splitAt i <;> simp [liftSkew,hs.diag]
  off := fun i j h => lift_off A hs _ _ (fun he => h (split_bij.1 he))

theorem initial : SkewSeed (0 : Mat 0) where
  gram := by simp
  skew := by simp
  diag := fun _ => rfl
  off := fun i j h => False.elim (h (Subsingleton.elim (α := Fin 1) i j))

theorem seeds (k : ℕ) : ∃ m, m+1 = 2^k ∧ ∃ A : Mat m, SkewSeed A := by
  induction k with
  | zero => exact ⟨0,rfl,0,initial⟩
  | succ k ih =>
    obtain ⟨m,hm,A,hA⟩ := ih
    exact ⟨2*m+1, by rw [pow_succ,←hm];omega, bigger A,hA.grow⟩

#print axioms seeds

end Cyclic
