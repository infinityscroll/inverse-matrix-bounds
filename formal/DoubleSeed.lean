import Slots

/-! A pair of equal time cycles from any conference matrix,
    with constant involution Q and rank-one W on each pair. -/
namespace Cyclic.Bin
open Matrix
variable {m : ℕ}

def twin (A : Mat m) : Sq (Halves m) := fromBlocks A A A (-A)
def swap (m : ℕ) : Sq (Halves m) := fromBlocks 0 (-1) (-1) 0
def ripple (m : ℕ) : Sq (Halves m) := fromBlocks 1 (-1) 1 (-1)

theorem gram_twin (A : Mat m) (hg : Aᵀ * A = (m:ℤ) • (1 : Mat m)) :
    (twin A)ᵀ * twin A = (2*(m:ℤ)) • (1 : Sq (Halves m)) := by
  rw [twin,fromBlocks_transpose,fromBlocks_multiply,transpose_neg]
  simp only [Matrix.mul_neg,Matrix.neg_mul,neg_neg,hg,add_neg_cancel,two_mul,add_smul]
  rw [←fromBlocks_one (l := Idx m) (m := Idx m) (α := ℤ),fromBlocks_smul]
  ext i j
  cases i <;> cases j <;> simp

theorem inv_swap : swap m * swap m = 1 := by
  simp only [swap,fromBlocks_multiply,Matrix.mul_neg,Matrix.neg_mul,neg_neg,
    Matrix.one_mul,Matrix.zero_mul,neg_zero,zero_add,add_zero,fromBlocks_one]

theorem nil_ripple : ripple m * ripple m = 0 := by
  simp only [ripple,fromBlocks_multiply,Matrix.mul_neg,Matrix.neg_mul,neg_neg,
    Matrix.one_mul,add_neg_cancel,neg_add_cancel]
  ext i j
  cases i <;> cases j <;> simp

theorem swap_ripple : ripple m * swap m = -(swap m * ripple m) := by
  simp only [ripple,swap,fromBlocks_multiply,Matrix.mul_neg,Matrix.neg_mul,neg_neg,
    Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,neg_zero]
  ext i j
  cases i <;> cases j <;> simp

def join (A : Sq (Halves m)) : Mat (2*m+1) := A.submatrix separate separate

theorem join_mul (A B : Sq (Halves m)) : join A * join B = join (A*B) := by
  change A.submatrix (both m) (both m) * B.submatrix (both m) (both m) = _
  rw [submatrix_mul_equiv]
  rfl

theorem join_one : join (1 : Sq (Halves m)) = 1 := submatrix_one_equiv (both m)

def design (A : Mat m) : Data (2*m+1) :=
  ⟨2*(m:ℤ),join (twin A),join (swap m),join (swap m),join (ripple m),join (ripple m)⟩

theorem identities (A : Mat m) (hg : Aᵀ * A = (m:ℤ) • (1 : Mat m)) :
    Identities (design A) where
  gram := by
    change join (twin A)ᵀ * join (twin A) = _
    rw [join_mul,gram_twin _ hg]
    change (2*(m:ℤ)) • join (1 : Sq (Halves m)) = _
    rw [join_one]
    rfl
  qg := by simp only [design,join_mul,inv_swap,join_one]
  gq := by simp only [design,join_mul,inv_swap,join_one]
  nil := by
    simp only [design,join_mul,nil_ripple]
    rfl
  skew := by
    simp only [design,join_mul,swap_ripple]
    rfl

end Cyclic.Bin
