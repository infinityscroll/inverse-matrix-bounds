import Walsh
namespace Cyclic.Bin
open Matrix

variable {I : Type} [DecidableEq I] [Fintype I]

def Hit (C : Sq I) (j : I) (z : ℤ) :=
  |C.det| = 4 ∧ ∃ x, C *ᵥ x = Pi.single j 4 ∧ x j = -2*z

def extend (C : Sq I) (a b : I → ℤ) := edge (C + outer a b) a b 1

theorem ext_det (C : Sq I) (a b : I → ℤ) : (extend C a b).det = C.det := by
  simpa only [extend,one_pow,one_mul,one_smul,add_sub_cancel_right,mul_one] using
    edge_det (C+outer a b) a b 1

omit [DecidableEq I] in
theorem ext_act (C : Sq I) (a b x : I → ℤ) :
    extend C a b *ᵥ Sum.elim x (fun _ => -(b ⬝ᵥ x)) = Sum.elim (C *ᵥ x) 0 := by
  have h : outer a b *ᵥ x = (b ⬝ᵥ x) • a := by
    ext i
    simp only [mulVec,dotProduct,outer_val,Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
    rw [mul_comm]
  rw [extend,edge_act,add_mulVec,h,neg_smul,add_neg_cancel_right,one_mul,add_neg_cancel]
  rfl

theorem Hit.extend {C : Sq I} {j : I} {z : ℤ} (h : Hit C j z) (a b : I → ℤ) :
    Hit (Bin.extend C a b) (Sum.inl j) z := by
  obtain ⟨hd,x,hx,he⟩ := h
  refine ⟨by rw [ext_det,hd],Sum.elim x (fun _ => -(b ⬝ᵥ x)),?_,he⟩
  rw [ext_act,hx]
  funext i
  cases i <;> simp [Pi.single_apply]

def fixCol (C : Sq I) (k : I) :=
  extend C (fun i => if C i k = -1 then 1 else 0) (Pi.single k 1)

def good (C : Sq I) (s : Set I) := ∀ i j, bit (C i j) ∨ C i j = -1 ∧ j ∈ s

omit [Fintype I] in
theorem good.fix {C : Sq I} {s : Set I} (h : good C s) (k : I) :
    good (fixCol C k) (Sum.inl '' (s \ {k})) := by
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · rw [fixCol,extend,edge,fromBlocks_apply₁₁,add_apply,outer_val,Pi.single_apply]
    by_cases e : j = k
    · subst j
      left
      rcases h i k with (hh|hh)|⟨hh,_⟩ <;> simp [hh,bit]
    · rw [if_neg e,mul_zero,add_zero]
      rcases h i j with hh|⟨hh,hj⟩
      · exact Or.inl hh
      · exact Or.inr ⟨hh,j,⟨hj,e⟩,rfl⟩
  · left
    simp only [fixCol,extend,edge,fromBlocks_apply₁₂,replicateCol_apply]
    split <;> simp [bit]
  · left
    simp only [fixCol,extend,edge,fromBlocks_apply₂₁,replicateRow_apply,Pi.single_apply]
    split <;> simp [bit]
  · left
    simp [fixCol,extend,edge,bit]

theorem Hit.fix {C : Sq I} {j : I} {z : ℤ} (h : Hit C j z) (k : I) :
    Hit (fixCol C k) (Sum.inl j) z := h.extend _ _

abbrev Triple (I : Type) := Plus (Plus (Plus I))
def nest {I : Type} (i : I) : Triple I := Sum.inl (Sum.inl (Sum.inl i))

theorem finish {C : Sq I} {j : I} {z : ℤ} (h : Hit C j z) (a b c : I)
    (hc : good C {a,b,c}) :
    ∃ D : Sq (Triple I), Hit D (nest j) z ∧ ∀ i k, bit (D i k) := by
  have f : good (fixCol C a) {Sum.inl b,Sum.inl c} := by
    intro u v
    rcases hc.fix a u v with hh|⟨hh,w,⟨hw,ne⟩,rfl⟩
    · exact Or.inl hh
    · right
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw ne ⊢
      exact ⟨hh,by rcases hw with e|e|e <;> first | contradiction | simp [e]⟩
  have g : good (fixCol (fixCol C a) (Sum.inl b)) {Sum.inl (Sum.inl c)} := by
    intro u v
    rcases f.fix (Sum.inl b) u v with hh|⟨hh,w,⟨hw,ne⟩,rfl⟩
    · exact Or.inl hh
    · right
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw ne ⊢
      exact ⟨hh,by rcases hw with e|e <;> first | contradiction | simp [e]⟩
  refine ⟨_,((h.fix a).fix (Sum.inl b)).fix (Sum.inl (Sum.inl c)),?_⟩
  intro u v
  rcases g.fix (Sum.inl (Sum.inl c)) u v with hh|⟨_,w,⟨hw,ne⟩,_⟩
  · exact hh
  · exact (ne hw).elim

end Cyclic.Bin
