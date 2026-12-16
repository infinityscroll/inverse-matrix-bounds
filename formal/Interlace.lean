import Radius

/-!
Interlacing two copies of any weighing matrix with zero diagonal
meets the support conditions for Cyclic.integer_matrix.
-/
namespace Cyclic
open Matrix

variable {m : ℕ}

abbrev Two (m : ℕ) := Idx (2*m+1)
abbrev Halves (m : ℕ) := Idx m ⊕ Idx m

def half (i : Two m) : Idx m :=
  ⟨i.val / 2,by have hi := i.isLt; omega⟩

def splitAt (i : Two m) : Halves m :=
  if i.val % 2 = 0 then Sum.inl (half i) else Sum.inr (half i)

theorem split_bij : Function.Bijective (@splitAt m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j e
    unfold splitAt at e
    split at e <;> split at e
    · have h := congrArg Fin.val (Sum.inl.inj e)
      change i.val/2 = j.val/2 at h
      exact Fin.ext (by omega)
    · contradiction
    · contradiction
    · have h := congrArg Fin.val (Sum.inr.inj e)
      change i.val/2 = j.val/2 at h
      exact Fin.ext (by omega)
  · simp only [Two, Idx, Halves, Fintype.card_fin, Fintype.card_sum]
    omega

noncomputable def sep (m : ℕ) : Two m ≃ Halves m :=
  Equiv.ofBijective _ split_bij

theorem swap_parity (i : Two m) :
    (advance i).val % 2 ≠ i.val % 2 := by
  induction i using Fin.lastCases with
  | last =>
    simp only [advance, Fin.lastCases_last, Fin.val_zero, Fin.val_last]
    omega
  | cast i =>
    simp only [advance, Fin.lastCases_castSucc, Fin.val_succ, Fin.coe_castSucc]
    omega

def duplicate (A : Mat m) : Matrix (Halves m) (Halves m) ℤ :=
  fromBlocks A 0 0 A

def lace (A : Mat m) : Mat (2*m+1) :=
  (duplicate A).submatrix splitAt splitAt

theorem lace_gram (A : Mat m) (D : ℤ) (hG : Aᵀ * A = D • (1 : Mat m)) :
    (lace A)ᵀ * lace A = D • (1 : Mat (2*m+1)) := by
  have hd : (duplicate A)ᵀ * duplicate A = D • (1 : Matrix (Halves m) (Halves m) ℤ) := by
    unfold duplicate
    rw [fromBlocks_transpose,fromBlocks_multiply]
    simp only [transpose_zero,zero_mul,mul_zero,hG,add_zero,zero_add]
    rw [← fromBlocks_one (l := Idx m) (m := Idx m) (α := ℤ), fromBlocks_smul]
    simp
  change ((duplicate A).submatrix (sep m) (sep m))ᵀ *
    (duplicate A).submatrix (sep m) (sep m) = _
  rw [transpose_submatrix,submatrix_mul_equiv,hd]
  change D • ((1 : Matrix (Halves m) (Halves m) ℤ).submatrix (sep m) (sep m)) = _
  rw [submatrix_one_equiv]

theorem diag_lace (A : Mat m) (hA : ∀ i, A i i = 0) (i : Two m) :
    lace A i i = 0 := by
  change duplicate A (splitAt i) (splitAt i) = 0
  cases splitAt i <;> apply hA

theorem parity_lace (A : Mat m) (i j : Two m)
    (hne : i.val % 2 ≠ j.val % 2) : lace A i j = 0 := by
  change duplicate A (splitAt i) (splitAt j) = 0
  unfold splitAt
  split <;> split
  · omega
  · rfl
  · rfl
  · omega

theorem lace_good (A : Mat m) (D : ℤ) (hG : Aᵀ * A = D • (1 : Mat m))
    (hA : ∀ i j, ternary (A i j)) (hd : ∀ i, A i i = 0) : Good D (lace A) where
  gram := lace_gram A D hG
  alphabet := by
    intro i j
    change ternary (duplicate A (splitAt i) (splitAt j))
    cases splitAt i <;> cases splitAt j
    · exact hA _ _
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hA _ _
  diag := diag_lace A hd
  next := fun i => parity_lace A i _ (swap_parity i).symm
  disjoint := by
    intro i j
    by_cases he : i.val % 2 = j.val % 2
    · right
      exact parity_lace A j _ (he ▸ (swap_parity i).symm)
    · exact Or.inl (parity_lace A i j he)

theorem interlaced (A : Mat m) (D r : ℤ) (hr : 1 ≤ r)
    (hG : Aᵀ * A = D • (1 : Mat m))
    (hA : ∀ i j, ternary (A i j)) (hd : ∀ i, A i i = 0) :
    Fintype.card (Board (2*m+1)) = 4*(m+1)+1 ∧
    (∀ i j, |square r (lace A) i j| ≤ r) ∧
    |(square r (lace A)).det| = 1 ∧
    (square r (lace A))⁻¹ tip tip = (4*r^2*D)^(2*(m+1))-1 := by
  obtain ⟨hc,ha,hd',hi⟩ := integer_matrix hr (lace_good A D hG hA hd)
  refine ⟨hc.trans (by omega),ha,hd',?_⟩
  rw [hi, show 2*m+1+1 = 2*(m+1) by omega]

#print axioms interlaced
end Cyclic
