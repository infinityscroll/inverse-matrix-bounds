import Repair

/-! Entrywise support assumptions sufficient for binary witnesses. -/
namespace Cyclic.Bin
open Matrix
variable {n : ℕ}

structure Covers (a : Data n) : Prop where
  tl : ∀ i j, |(1 : Mat n) i j| + |a.A i j| + |a.Q i j| = 1
  br : ∀ i j, |(1 : Mat n) i j| + |a.A i j| + |a.G i j| = 1
  tr : ∀ i j, |a.A j i| + |a.R i j| = 1
  bl : ∀ i j, |a.A j (advance i)| + |a.W i (j-1)| = 1

theorem blocks {a : Data n} (e : Covers a) (i j : Side n) :
    |(1 : Sq (Side n)) i j| + |T a i j| + |V a i j| + |B a i j| = 1 := by
  rcases i with (i|i) <;> rcases j with (j|j)
  · simpa [T,V,B,one_apply] using e.tl i j
  · simpa [T,V,B,one_apply] using e.tr i j
  · simpa [T,V,B,one_apply,prior,later] using e.bl i j
  · simpa [T,V,B,one_apply] using e.br i j

theorem one_of_four (w x y z : ℤ) (h : |w| + |x| + |y| + |z| = 1) :
    sign (w+y+(x+z)) ∧ sign (w+y+ -(x+z)) ∧ sign (w+ -y+(x+ -z)) ∧
      sign (w+ -y+ -(x+ -z)) := by
  simp only [abs_eq_max_neg,sign] at *
  omega

theorem supports {a : Data n} (e : Covers a) : signs (H a) := by
  intro i j
  rw [H,had,M,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg]
  rcases i with (i|i) <;> rcases j with (j|j)
  · exact (one_of_four _ _ _ _ (blocks e i j)).1
  · exact (one_of_four _ _ _ _ (blocks e i j)).2.1
  · exact (one_of_four _ _ _ _ (blocks e i j)).2.2.1
  · exact (one_of_four _ _ _ _ (blocks e i j)).2.2.2

theorem binary {a : Data n} (e : Identities a) (hs : Covers a) :
    Witness (4*(n+1)+6) ((a.D^2)^(n+1)-1) := by
  have ha : ∀ i, ternary (a.Q i 0) := by
    intro i
    have h := hs.tl i 0
    simp only [abs_eq_max_neg,ternary] at *
    omega
  have h := from_data e (supports hs) ha
  have he : Fintype.card (Doub n) = 4*(n+1) := by
    simp only [Doub,Side,Idx,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [he] at h
  exact h

#print axioms binary
end Cyclic.Bin
