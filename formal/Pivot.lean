import Seam

/-! Determinant effect of adjoining the all-ones pivot. Everything up to the
    final extraction of an inverse entry takes place over the integers. -/
namespace Cyclic.Bin
open Matrix

variable {I : Type} [DecidableEq I] [Fintype I]

abbrev Sq (I : Type) := Matrix I I ℤ
def edge (K : Sq I) (a b : I → ℤ) (d : ℤ) : Sq (Plus I) :=
  fromBlocks K (replicateCol Unit a) (replicateRow Unit b) (d • (1 : Sq Unit))

def outer (a b : I → ℤ) := replicateCol Unit a * replicateRow Unit b

omit [DecidableEq I] [Fintype I] in
theorem outer_val (a b : I → ℤ) (i j : I) : outer a b i j = a i * b j := by
  simp [outer,mul_apply]

omit [DecidableEq I] in
theorem edge_act (K : Sq I) (a b : I → ℤ) (d : ℤ) (v : I → ℤ) (t : ℤ) :
    edge K a b d *ᵥ Sum.elim v (fun _ => t) =
      Sum.elim (K *ᵥ v + t • a) (fun _ => b ⬝ᵥ v + d*t) := by
  rw [edge,fromBlocks_mulVec]
  change Sum.elim (K *ᵥ v + replicateCol Unit a *ᵥ (fun _ => t))
    (replicateRow Unit b *ᵥ v + (d • (1 : Sq Unit)) *ᵥ (fun _ => t)) = _
  rw [smul_mulVec_assoc,one_mulVec]
  have h : replicateCol Unit a *ᵥ (fun _ => t) = t • a := by
    ext i
    simp [mulVec,dotProduct,mul_comm]
  rw [h]
  rfl

theorem edge_det (K : Sq I) (a b : I → ℤ) (d : ℤ) :
    d^Fintype.card I * (edge K a b d).det = (d • K - outer a b).det * d := by
  let L : Sq (Plus I) := fromBlocks (d • (1 : Sq I)) (-(replicateCol Unit a)) 0 1
  have hl : L.det = d^Fintype.card I := by
    simp only [L,det_fromBlocks_zero₂₁,det_smul,det_one,mul_one]
  have he : L * edge K a b d =
      fromBlocks (d • K - outer a b) 0 (replicateRow Unit b) (d • (1 : Sq Unit)) := by
    rw [edge]
    dsimp only [L]
    rw [fromBlocks_multiply]
    simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.neg_mul,smul_neg,Matrix.mul_smul,
      Matrix.mul_one,Matrix.zero_mul,zero_add,add_neg_cancel,outer,sub_eq_add_neg]
  rw [← hl,← det_mul,he,det_fromBlocks_zero₁₂,det_smul]
  simp

def bits (H : Sq I) : Sq I := Matrix.of fun i j => (1 - H i j)/2
def sign (x : ℤ) := x = 1 ∨ x = -1
def ternary (x : ℤ) := x = -1 ∨ x = 0 ∨ x = 1
def bit (x : ℤ) := x = 0 ∨ x = 1
def signs (H : Sq I) := ∀ i j, sign (H i j)

omit [DecidableEq I] [Fintype I] in
theorem bit_val (H : Sq I) (hH : signs H) (i j : I) :
    bit (bits H i j) ∧ 2 * bits H i j = 1 - H i j := by
  rcases hH i j with h|h <;> simp [bits,bit,h]

def ones (I : Type) : Plus I → ℤ := Sum.elim (fun _ => 1) 0
def framed (H : Sq I) (g q : I → ℤ) :=
  edge (border (bits H) g q) (ones I) (ones I) 2

def scale (I : Type) [DecidableEq I] (a d : ℤ) : Sq (Plus I) :=
  fromBlocks (a • (1 : Sq I)) 0 0 (d • (1 : Sq Unit))

theorem scale_det (a d : ℤ) : (scale I a d).det = a^Fintype.card I * d := by
  simp only [scale,det_fromBlocks_zero₂₁,det_smul,det_one,mul_one,Fintype.card_unit,pow_one]

theorem numerator (H : Sq I) (hH : signs H) (g q : I → ℤ) :
    (2:ℤ) • border (bits H) g q - outer (ones I) (ones I) =
      scale I (-1) 2 * border H g q * scale I 1 (-2) := by
  rw [scale,scale,border,border,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,one_smul,smul_zero]
  ext i j
  rw [sub_apply,smul_apply,smul_eq_mul]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [sub_apply,smul_apply,outer_val,ones,Sum.elim_inl,
        fromBlocks_apply₁₁,smul_eq_mul,(bit_val _ hH i j).2]
      ring
    | inr j => simp [outer_val,ones]
  | inr i => cases j <;> simp [outer_val,ones]

theorem framed_det (H : Sq I) (hH : signs H) (g q : I → ℤ)
    (hd : |(border H g q).det| = 2 ^ Fintype.card I) :
    |(framed H g q).det| = 4 := by
  have h := congrArg abs (edge_det (border (bits H) g q) (ones I) (ones I) 2)
  rw [numerator H hH,det_mul,det_mul,scale_det,scale_det] at h
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (by decide : (0:ℤ)<2),
    hd,Plus,Fintype.card_sum,Fintype.card_unit,pow_succ] at h
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^Fintype.card I * 2 ≠ 0)
  rw [framed,h]
  ring

end Cyclic.Bin
