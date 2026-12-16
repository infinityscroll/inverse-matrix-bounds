import RationalEntry

/-! Four appended rows turn the framed matrix into a binary one.
    The first corrects the coefficient 2. The other three deal with
    all possible columns containing a minus sign. -/
namespace Cyclic.Bin
open Matrix

variable {I : Type} [DecidableEq I] [Fintype I]
abbrev split (K : Sq I) (a : I → ℤ) :=
  extend (edge K a a 2) (Pi.single last 1) (Pi.single last (-1))

omit [Fintype I] in
theorem split_ok (K : Sq I) (a : I → ℤ) (ha : ∀ i, bit (a i)) (u v : I)
    (hk : good K {u,v}) :
    good (split K a) {Sum.inl last,Sum.inl (Sum.inl u),Sum.inl (Sum.inl v)} := by
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · rw [split,extend,edge,fromBlocks_apply₁₁,add_apply,outer_val]
    rcases i with (i|i) <;> rcases j with (j|j)
    · simp only [edge,fromBlocks_apply₁₁,Pi.single_apply,last,reduceCtorEq,if_false,
        zero_mul,add_zero]
      rcases hk i j with h|⟨h,hj⟩
      · exact Or.inl h
      · exact Or.inr ⟨h,by simpa [last] using hj⟩
    · left
      simpa [edge,Pi.single_apply,last] using ha i
    · left
      simpa [edge,Pi.single_apply,last] using ha j
    · left
      rw [edge,fromBlocks_apply₂₂,smul_apply]
      norm_num [bit,last,Pi.single_apply]
  · left
    simp only [split,extend,edge,fromBlocks_apply₁₂,replicateCol_apply,Pi.single_apply]
    split <;> simp [bit]
  · cases j <;> simp [split,extend,edge,last,Pi.single_apply,bit]
  · left
    simp [split,extend,edge,bit]

omit [DecidableEq I] [Fintype I] in
theorem bw (Y : Sq I) (hy : signs Y) (b t : I → ℤ) (k : I)
    (hb : ∀ i, ternary (b i)) (ht : ∀ i, bit (t i) ∨ t i = -1 ∧ i = k) :
    good (border (bits Y) b t) {last,Sum.inl k} := by
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · exact Or.inl (bit_val _ hy _ _).1
  · rcases hb i with h|h|h <;> simp [border,last,h,bit]
  · simpa [border,last] using ht j
  · simp [border,bit]

theorem close {C : Sq I} {j : I} {z : ℤ} (h : Hit C j z) (a b c : I)
    (hc : good C {a,b,c}) :
    Witness (Fintype.card I + 3) z := by
  obtain ⟨D,hd,hb⟩ := finish h a b c hc
  apply witness hd hb
  simp only [Triple,Plus,Fintype.card_sum,Fintype.card_unit]

theorem binary_repair (Y : Sq I) (hy : signs Y) (b t : I → ℤ) (k : I) (z : ℤ)
    (hb : ∀ i, ternary (b i)) (ht : ∀ i, bit (t i) ∨ t i = -1 ∧ i = k)
    (h : Hit (framed Y b t) (Sum.inl last) z) :
    Witness (Fintype.card I + 6) z :=
  by
    have hg := bw Y hy b t k hb ht
    have ho : ∀ i, bit (ones I i) := by intro i; cases i <;> simp [ones,bit]
    have hs := split_ok _ (ones I) ho last (Sum.inl k) hg
    have hl := h.extend (Pi.single last 1) (Pi.single last (-1))
    have hh := close hl (Sum.inl last) (Sum.inl (Sum.inl last)) (Sum.inl (Sum.inl (Sum.inl k))) hs
    simpa only [Plus,Fintype.card_sum,Fintype.card_unit] using hh

variable {n : ℕ}

theorem gf (a : Data n) (ha : ∀ i, ternary (a.Q i 0)) : ∀ i, ternary (g a i) := by
  rw [show g a = Sum.elim (pair (a.Q *ᵥ pin 1) 0) (-(pair (a.Q *ᵥ pin 1) 0)) by
    rw [g,had,fromBlocks_mulVec]
    change Sum.elim ((1 : Sq (Side n)) *ᵥ 0 + (1 : Sq (Side n)) *ᵥ pair (a.Q *ᵥ pin 1) 0)
      ((1 : Sq (Side n)) *ᵥ 0 + (-(1 : Sq (Side n))) *ᵥ pair (a.Q *ᵥ pin 1) 0) = _
    rw [neg_mulVec,one_mulVec,one_mulVec,zero_add,zero_add]]
  rw [pin,mulVec_single_one]
  intro i
  rcases i with ((i|i)|(i|i))
  · exact ha i
  · exact Or.inr (Or.inl rfl)
  · rcases ha i with h|h|h <;> simp [pair,ternary,h]
  · simp [pair,ternary]

theorem qf (n : ℕ) : ∀ i, bit (q n i) ∨ q n i = -1 ∧ i = fstIdx n := by
  rw [q,testRow,single_one_vecMul]
  intro i
  rcases i with (j|j) <;> by_cases e : (Sum.inl 0 : Side n) = j <;>
    simp [fstIdx,had,one_apply,bit,e,Ne.symm]

theorem from_data {a : Data n} (ea : Identities a) (hs : signs (H a))
    (ha : ∀ i, ternary (a.Q i 0)) :
    Witness (Fintype.card (Doub n) + 6) ((a.D^2)^(n+1)-1) :=
  binary_repair (H a) hs (g a) (q n) (fstIdx n) ((a.D^2)^(n+1)-1)
    (gf a ha) (qf n) ⟨det_four ea hs,frame_hit ea hs⟩

end Cyclic.Bin
