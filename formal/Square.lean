import System

/-! Turn the integer system into a single matrix, keeping its unit minor
    and the lower right inverse entry. -/
namespace Cyclic
open Matrix

abbrev Side (n : ℕ) := Idx n ⊕ Idx n
abbrev Board (n : ℕ) := Side n ⊕ Unit
def tip {n : ℕ} : Board n := Sum.inr ()

variable {n : ℕ}

def pair (x y : Vec n) := Sum.elim x y
def stack (x y : Vec n) (t : ℤ) : Board n → ℤ :=
  Sum.elim (pair x y) (fun _ => t)

def inside (r : ℤ) (T : Mat n) : Matrix (Side n) (Side n) ℤ :=
  fromBlocks (1 + r • T + r • shift T) (r • shift T - r • T)
    (r • T - r • shift T) (1 - r • T - r • shift T)

def right (n : ℕ) : Matrix (Side n) Unit ℤ :=
  Matrix.of fun i _ => pair (pin 1) (-(pin 1)) i

def bottom (r : ℤ) (T : Mat n) : Matrix Unit (Side n) ℤ :=
  Matrix.of fun _ i => pair ((1 + r • T) 0) ((-(r • T)) 0) i

def square (r : ℤ) (T : Mat n) : Matrix (Board n) (Board n) ℤ :=
  fromBlocks (inside r T) (right n) (bottom r T) 0

theorem inside_action (r : ℤ) (T : Mat n) (x y : Vec n) :
    inside r T *ᵥ pair x y = pair
      (x + r • (T *ᵥ (x-y)) + r • (shift T *ᵥ (x+y)))
      (y + r • (T *ᵥ (x-y)) - r • (shift T *ᵥ (x+y))) := by
  unfold inside
  rw [fromBlocks_mulVec]
  change pair (_ *ᵥ x + _ *ᵥ y) (_ *ᵥ x + _ *ᵥ y) = _
  simp only [add_mulVec, sub_mulVec, smul_mulVec_assoc, one_mulVec,
    mulVec_add, mulVec_sub, smul_add, smul_sub]
  abel_nf

theorem right_action (t : ℤ) :
    right n *ᵥ (fun _ => t) = pair (pin t) (-(pin t)) := by
  funext i
  cases i with
  | inl j => simp [mulVec, dotProduct, right, pair, pin, Pi.single_apply, ite_mul]
  | inr j => simp [mulVec, dotProduct, right, pair, pin, Pi.single_apply, ite_mul]

theorem bottom_action (r : ℤ) (T : Mat n) (x y : Vec n) :
    bottom r T *ᵥ pair x y = fun _ => (x + r • (T *ᵥ (x-y))) 0 := by
  funext i
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  change (((1 + r • T) *ᵥ x) 0 + ((-(r • T)) *ᵥ y) 0) = _
  simp only [add_mulVec, neg_mulVec, one_mulVec, smul_mulVec_assoc, mulVec_sub,
    smul_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  abel

theorem square_action (r : ℤ) (T : Mat n) (x y : Vec n) (t : ℤ) :
    square r T *ᵥ stack x y t = stack
      (x + r • (T *ᵥ (x-y)) + r • (shift T *ᵥ (x+y)) + pin t)
      (y + r • (T *ᵥ (x-y)) - r • (shift T *ᵥ (x+y)) - pin t)
      ((x + r • (T *ᵥ (x-y))) 0) := by
  unfold square
  rw [fromBlocks_mulVec]
  change Sum.elim (inside r T *ᵥ pair x y + right n *ᵥ (fun _ => t))
    (bottom r T *ᵥ pair x y + 0 *ᵥ (fun _ => t)) = _
  rw [inside_action, right_action, bottom_action, zero_mulVec, add_zero]
  funext i
  rcases i with (j|k)
  · cases j <;> simp [stack,pair,sub_eq_add_neg]
  · rfl

theorem square_det (r D : ℤ) (T : Mat n) (hG : Tᵀ * T = D • (1 : Mat n)) :
    IsUnit (square r T).det := by
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_surjective_iff_isUnit.mp
  intro u
  let a : Vec n := fun i => u (Sum.inl (Sum.inl i))
  let b : Vec n := fun i => u (Sum.inl (Sum.inr i))
  obtain ⟨x,y,t,hx,hy,hz,_⟩ := solve r D T hG a b (u tip)
  refine ⟨stack x y t, ?_⟩
  rw [square_action, hx, hy, hz]
  funext i
  rcases i with (i|i)
  · cases i <;> rfl
  · rfl

theorem inverse_entry (r D : ℤ) (T : Mat n) (hG : Tᵀ * T = D • (1 : Mat n)) :
    (square r T)⁻¹ tip tip = (4*r^2*D)^(n+1)-1 := by
  obtain ⟨x,y,t,hx,hy,hz,ht⟩ := solve r D T hG 0 0 1
  have he : square r T *ᵥ stack x y t = Pi.single tip 1 := by
    rw [square_action, hx, hy, hz]
    funext i
    cases i with
    | inl i => cases i <;> simp [stack,pair,tip,Pi.single_apply]
    | inr i => simp [stack,tip,Pi.single_apply]
  have hi := congrArg (square r T)⁻¹.mulVec he
  rw [mulVec_mulVec, nonsing_inv_mul _ (square_det r D T hG), one_mulVec,
    mulVec_single_one] at hi
  exact (congrFun hi tip).symm.trans (ht rfl rfl rfl)

end Cyclic
