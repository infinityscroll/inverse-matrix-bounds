import Square

/-! One run around the cycle now takes two steps. Complementary
    supports allow the four blocks of a sign matrix to be recovered.
    This module works with integer-valued block equations. -/
namespace Cyclic.Bin
open Matrix
variable {n : ℕ}

structure Data (n : ℕ) where
  D : ℤ
  A : Mat n
  Q : Mat n
  G : Mat n
  W : Mat n
  R : Mat n

structure Identities (a : Data n) : Prop where
  gram : a.Aᵀ * a.A = a.D • (1 : Mat n)
  qg : a.Q * a.G = 1
  gq : a.G * a.Q = 1
  nil : a.W * a.W = 0
  skew : a.R * a.Q = -(a.Q * a.W)

def turn (x : Vec n) : Vec n := x ∘ advance
def prior (A : Mat n) : Mat n := Matrix.of fun i j => A (advance i) j
def later (A : Mat n) : Mat n := Matrix.of fun i j => A i (j-1)

theorem advance_eq (i : Idx n) : advance i = i+1 := by
  induction i using Fin.lastCases with
  | last => simp [advance]
  | cast i =>
    rw [advance,Fin.lastCases_castSucc]
    apply Fin.ext
    rw [Fin.val_add_one,if_neg i.castSucc_ne_last,Fin.coe_castSucc,Fin.val_succ]

theorem prior_apply (A : Mat n) (x : Vec n) :
    prior A *ᵥ x = turn (A *ᵥ x) := rfl

theorem later_apply (A : Mat n) (x : Vec n) :
    later A *ᵥ x = A *ᵥ turn x := by
  let f : Idx n ≃ Idx n := Equiv.subRight 1
  change A.submatrix id f *ᵥ x = _
  rw [submatrix_mulVec_equiv]
  have he : x ∘ f.symm = turn x := by
    ext i
    change x (i+1) = x (advance i)
    rw [advance_eq]
  rw [he,Function.comp_id]

variable {a : Data n}

def jump (a : Data n) := a.D • (1 : Mat n) - a.R
def leap (a : Data n) := a.D • (1 : Mat n) - a.W

theorem simplify (e : Identities a) :
    jump a * a.Q * leap a = a.D^2 • a.Q := by
  unfold jump leap
  rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,e.skew,sub_neg_eq_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one,add_mul,Matrix.smul_mul,Matrix.mul_assoc a.Q a.W a.W,
    e.nil,Matrix.mul_zero,add_zero,smul_add,smul_smul,pow_two]
  abel

theorem paired (e : Identities a) (x y : Vec n) (k : ℤ) :
    ∃ (v w : Vec n) (t : ℤ),
      a.Q *ᵥ v - jump a *ᵥ w + a.Q *ᵥ pin t = x ∧
      a.G *ᵥ w - leap a *ᵥ turn v = y ∧ v 0 = k ∧
      (x = 0 → y = 0 → k = 1 → t = (a.D^2)^(n+1)-1) := by
  let F := a.G *ᵥ (x + jump a *ᵥ (a.Q *ᵥ y))
  obtain ⟨v,t,hk,hv,ht⟩ := sol_spec (a.D^2) k F
  let w := a.Q *ᵥ (y + leap a *ᵥ turn v)
  have h : v = F + a.D^2 • turn v - pin t := by
    ext i
    exact hv i
  refine ⟨v,w,t,?_,?_,hk,?_⟩
  · have hh := congrArg a.Q.mulVec h
    simp only [F,mulVec_add,mulVec_sub,mulVec_smul,mulVec_mulVec _ a.Q a.G,e.qg,
      one_mulVec] at hh
    have hq : jump a *ᵥ (a.Q *ᵥ (leap a *ᵥ turn v)) = a.D^2 • (a.Q *ᵥ turn v) := by
      rw [mulVec_mulVec _ (jump a) a.Q, mulVec_mulVec,simplify e,smul_mulVec_assoc]
    dsimp only [w]
    rw [mulVec_add,mulVec_add, hq,hh]
    abel
  · dsimp only [w]
    rw [mulVec_mulVec,e.gq,one_mulVec]
    abel
  · rintro rfl rfl h1
    exact ht (by simp [F]) h1

end Cyclic.Bin
