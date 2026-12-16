import Complement
import Skew

/-! Two consecutive copies of k+1 time slots. The cyclic successor
    respects the time classes, including both wrap positions. -/
namespace Cyclic.Bin
open Matrix
variable {m : ℕ}

def slot (i : Two m) : Idx m :=
  ⟨if i.val < m+1 then i.val else i.val - (m+1),by
    have hi := i.isLt
    split <;> omega⟩

def separate (i : Two m) : Halves m :=
  if i.val < m+1 then Sum.inl (slot i) else Sum.inr (slot i)

theorem separate_bij : Function.Bijective (@separate m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j e
    unfold separate at e
    split at e <;> split at e
    · have h := congrArg Fin.val (Sum.inl.inj e)
      simp only [slot] at h
      exact Fin.ext (by split_ifs at h; omega)
    · contradiction
    · contradiction
    · have h := congrArg Fin.val (Sum.inr.inj e)
      simp only [slot] at h
      exact Fin.ext (by split_ifs at h; omega)
  · simp only [Two,Idx,Halves,Fintype.card_fin,Fintype.card_sum]
    omega

noncomputable def both (m : ℕ) : Two m ≃ Halves m := Equiv.ofBijective _ separate_bij

theorem slot_advance (i : Two m) : slot (advance i) = advance (slot i) := by
  apply Fin.ext
  rw [advance_eq,advance_eq,Fin.val_add_one]
  simp only [Fin.ext_iff,Fin.val_last,slot,Fin.val_add_one]
  have hi := i.isLt
  split_ifs <;> omega

theorem match_slots (i j : Two m) : slot (advance i) = slot j ↔ slot i = slot (j-1) := by
  have h := slot_advance (j-1)
  rw [advance_eq,sub_add_cancel,advance_eq] at h
  rw [slot_advance,advance_eq,h,add_left_inj]

def loc (i : Halves m) : Idx m := Sum.elim id id i

theorem loc_sep (i : Two m) : loc (separate i) = slot i := by
  simp only [separate,loc]
  split <;> rfl

end Cyclic.Bin
