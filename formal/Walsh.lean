import Pivot
namespace Cyclic.Bin
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

def enlarge (X : Sq I) : Sq (Plus I) :=
  fromBlocks X 0 0 1

omit [DecidableEq I] in
theorem lift_border (X N : Sq I) (b t : I → ℤ) :
    border (X*N*X) (X *ᵥ b) (t ᵥ* X) = enlarge X * border N b t * enlarge X := by
  have hc : X * replicateCol Unit b = replicateCol Unit (X *ᵥ b) := rfl
  have hr : replicateRow Unit t * X = replicateRow Unit (t ᵥ* X) := rfl
  simp only [border,enlarge,fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,hc,hr]

theorem lift_det (X N : Sq I) (b t : I → ℤ) (hX : X * X = (2:ℤ) • (1 : Sq I))
    (hd : IsUnit (border N b t).det) :
    |(border (X*N*X) (X *ᵥ b) (t ᵥ* X)).det| = 2 ^ Fintype.card I := by
  have he : (enlarge X).det = X.det := by rw [enlarge,det_fromBlocks_zero₂₁,det_one,mul_one]
  have hu : |(border N b t).det| = 1 := by
    rcases Int.isUnit_iff.mp hd with h|h <;> simp [h]
  rw [lift_border,det_mul,det_mul,he,abs_mul,abs_mul,hu,mul_one,←abs_mul,←det_mul,hX,
    det_smul,det_one,mul_one,abs_pow,abs_of_pos (by decide : (0:ℤ)<2)]

def had (I : Type) [DecidableEq I] : Sq (I ⊕ I) := fromBlocks 1 1 1 (-1)

theorem had_sq : had I * had I = (2:ℤ) • (1 : Sq (I ⊕ I)) := by
  simp only [had,fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,
    neg_neg,add_neg_cancel]
  ext i j
  rw [smul_apply,smul_eq_mul,two_mul]
  cases i <;> cases j <;> simp [one_apply]

variable {n : ℕ}

def H (a : Data n) := had (Side n) * M a * had (Side n)
def g (a : Data n) := had (Side n) *ᵥ forceCol a
def q (n : ℕ) := testRow n ᵥ* had (Side n)
def frame (a : Data n) := framed (H a) (g a) (q n)

theorem det_four {a : Data n} (ea : Identities a) (hs : signs (H a)) :
    |(frame a).det| = 4 :=
  framed_det _ hs _ _ (lift_det _ _ _ _ had_sq (seam_det ea))

omit [DecidableEq I] in
theorem bit_product (Y : Sq I) (hy : signs Y) (v : I → ℤ) (i : I) :
    2 * (bits Y *ᵥ v) i = (∑ j, v j) - (Y *ᵥ v) i := by
  rw [mulVec,dotProduct,Finset.mul_sum,mulVec,dotProduct,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc,(bit_val _ hy i j).2,sub_mul,one_mul]

theorem lift_hit (X N : Sq I) (b t v : I → ℤ) (z : ℤ)
    (hX : X * X = (2:ℤ) • (1 : Sq I)) (hY : signs (X*N*X))
    (hn : N *ᵥ v + z • b = 0) (ht : t ⬝ᵥ v = 1) :
    ∃ u : Plus (Plus I) → ℤ,
      framed (X*N*X) (X *ᵥ b) (t ᵥ* X) *ᵥ u = Pi.single (Sum.inl last) 4 ∧
      u (Sum.inl last) = -2*z := by
  let x := X *ᵥ v
  let w := ∑ i, x i
  have hx : (X*N*X) *ᵥ x = (-2*z) • (X *ᵥ b) := by
    dsimp only [x]
    rw [← mulVec_mulVec,mulVec_mulVec v X X,hX,smul_mulVec_assoc,one_mulVec,
      mulVec_smul,← mulVec_mulVec,eq_neg_of_add_eq_zero_left hn,mulVec_neg,mulVec_smul]
    rw [MulAction.mul_smul,neg_smul,smul_neg]
  have hr : (t ᵥ* X) ⬝ᵥ x = 2 := by
    dsimp only [x]
    rw [← dotProduct_mulVec,mulVec_mulVec,hX,smul_mulVec_assoc,one_mulVec,
      dotProduct_smul,ht,smul_eq_mul,mul_one]
  let y : Plus I → ℤ := Sum.elim ((2:ℤ) • x) (fun _ => -2*z)
  refine ⟨Sum.elim y (fun _ => -w),?_,rfl⟩
  have hw : ones I ⬝ᵥ y = 2*w := by
    rw [dotProduct,Fintype.sum_sum_type]
    simp only [ones,y,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,one_mul,Pi.smul_apply,
      smul_eq_mul,Finset.sum_const_zero,add_zero,← Finset.mul_sum,w]
  rw [framed,edge_act,hw]
  dsimp only [y]
  rw [border_apply,dotProduct_smul,hr,mulVec_smul]
  funext i
  rcases i with ((i|i)|i)
  · have h := bit_product _ hY x i
    rw [hx,Pi.smul_apply,smul_eq_mul] at h
    simp only [Pi.single_apply,Sum.inl.injEq,last,reduceCtorEq,if_false,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,ones,Sum.elim_inl,h,w]
    ring
  · simp [ones,last,Pi.single_apply]
  · simp [last,Pi.single_apply]

abbrev FrameIdx (n : ℕ) := Plus (Big n)
def pick (n : ℕ) : FrameIdx n := Sum.inl last

theorem frame_hit {a : Data n} (ea : Identities a) (hs : signs (H a)) :
    ∃ u : FrameIdx n → ℤ, frame a *ᵥ u = Pi.single (pick n) 4 ∧
      u (pick n) = -2*((a.D^2)^(n+1)-1) := by
  obtain ⟨v,hv,he⟩ := hitting ea
  exact lift_hit _ _ _ _ v _ had_sq hs hv he

end Cyclic.Bin
