import Extend
namespace Cyclic.Bin
open Matrix

variable {I : Type} [DecidableEq I] [Fintype I]

theorem rational_hit {C : Sq I} {j : I} {z : ℤ} (h : Hit C j z) :
    ((Int.castRingHom ℚ).mapMatrix C)⁻¹ j j = -(z:ℚ)/2 := by
  obtain ⟨hd,x,hx,he⟩ := h
  let f := Int.castRingHom ℚ
  have hi : IsUnit ((f.mapMatrix C).det) := by
    rw [← RingHom.map_det,isUnit_iff_ne_zero]
    have hz : C.det ≠ 0 := by intro hh; rw [hh,abs_zero] at hd; contradiction
    change (C.det : ℚ) ≠ 0
    exact_mod_cast hz
  have hh : f.mapMatrix C *ᵥ (f ∘ x) = (4:ℚ) • Pi.single j (1 : ℚ) := by
    ext i
    rw [RingHom.mapMatrix_apply,←RingHom.map_mulVec,hx,Pi.smul_apply,smul_eq_mul]
    simp [Pi.single_apply,apply_ite f,mul_ite,f]
  have ht := congrArg (f.mapMatrix C)⁻¹.mulVec hh
  rw [mulVec_mulVec,nonsing_inv_mul _ hi,one_mulVec,mulVec_smul,mulVec_single_one] at ht
  have hs := congrFun ht j
  rw [Function.comp_apply,he,Pi.smul_apply,smul_eq_mul,transpose_apply] at hs
  change f _ = 4 * ((Int.castRingHom ℚ).mapMatrix C)⁻¹ j j at hs
  simp only [map_mul,map_neg,map_ofNat,Int.coe_castRingHom] at hs
  change -2 * (z:ℚ) = 4 * ((Int.castRingHom ℚ).mapMatrix C)⁻¹ j j at hs
  linarith only [hs]

def Witness (n : ℕ) (z : ℤ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧ |A.det| = 4 ∧
    ∃ i, ((Int.castRingHom ℚ).mapMatrix A)⁻¹ i i = -(z:ℚ)/2

theorem witness {C : Sq I} {j : I} {z : ℤ} (h : Hit C j z)
    (hb : ∀ i k, bit (C i k)) (n : ℕ) (hc : Fintype.card I = n) :
    Witness n z := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨C.submatrix e e, fun i k => hb (e i) (e k), ?_, e.symm j,?_⟩
  · rw [det_submatrix_equiv_self,h.1]
  · change (((Int.castRingHom ℚ).mapMatrix C).submatrix e e)⁻¹ (e.symm j) (e.symm j) = _
    rw [inv_submatrix_equiv,submatrix_apply,Equiv.apply_symm_apply,rational_hit h]

end Cyclic.Bin
