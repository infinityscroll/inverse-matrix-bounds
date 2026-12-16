import Closed

/-!
  Integer open chain. The two halves of the vector and the last scalar
  are separated. No division occurs when solving the system.
-/
namespace Cyclic
open Matrix

abbrev Idx (n : ℕ) := Fin (n+1)
abbrev Vec (n : ℕ) := Idx n → ℤ
abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℤ
variable {n : ℕ}

def shift (T : Mat n) : Mat n := Matrix.of fun i j => T j (advance i)

theorem transfer (D : ℤ) (T : Mat n) (hG : Tᵀ * T = D • (1 : Mat n))
    (x : Vec n) (i : Idx n) : (shift T *ᵥ (T *ᵥ x)) i = D * x (advance i) := by
  have ht : Tᵀ *ᵥ (T *ᵥ x) = D • x := by
    rw [mulVec_mulVec, hG, smul_mulVec_assoc, one_mulVec]
  exact congrFun ht (advance i)

def force (r D : ℤ) (T : Mat n) (a b : Vec n) : Vec n :=
  fun i => a i - r * (shift T *ᵥ (a+b)) i - 2*r^2*D * ((a+b) (advance i))

def pin (t : ℤ) : Vec n := Pi.single 0 t

theorem solve (r D : ℤ) (T : Mat n) (hG : Tᵀ * T = D • (1 : Mat n))
    (a b : Vec n) (k : ℤ) :
    ∃ (x y : Vec n) (t : ℤ),
     x + r • (T *ᵥ (x-y)) + r • (shift T *ᵥ (x+y)) + pin t = a ∧
     y + r • (T *ᵥ (x-y)) - r • (shift T *ᵥ (x+y)) - pin t = b ∧
     (x + r • (T *ᵥ (x-y))) 0 = k ∧
     (a = 0 → b = 0 → k = 1 → t = (4*r^2*D)^(n+1)-1) := by
  obtain ⟨v,t,hk,hv,ht⟩ := sol_spec (4*r^2*D) k (force r D T a b)
  let w := a+b
  let z := v + v - w
  let g := r • (T *ᵥ z)
  let x := v - g
  let y := w - v - g
  have hsub : x-y = z := by
    dsimp [x,y,z]
    abel
  have hadd : x+y = w - (g+g) := by
    dsimp [x,y]
    abel
  have hx : x + r • (T *ᵥ (x-y)) = v := by rw [hsub]; exact sub_add_cancel ..
  have hy : y + r • (T *ᵥ (x-y)) = w-v := by rw [hsub]; exact sub_add_cancel ..
  have hg (i : Idx n) : (shift T *ᵥ g) i = r * (D * z (advance i)) := by
    dsimp [g]
    rw [mulVec_smul,Pi.smul_apply, smul_eq_mul,transfer D T hG]
  have hv' (i : Idx n) : v i + r * (shift T *ᵥ (x+y)) i + pin t i = a i := by
    rw [hadd, mulVec_sub, mulVec_add _ g g, Pi.sub_apply, Pi.add_apply (shift T *ᵥ g) (shift T *ᵥ g), hg]
    have h := hv i
    dsimp only [force] at h
    change v i = a i - r * (shift T *ᵥ w) i - 2*r^2*D * w (advance i) +
      4*r^2*D * v (advance i) - pin t i at h
    simp only [z, Pi.sub_apply, Pi.add_apply]
    linear_combination h
  refine ⟨x,y,t,?_,?_,?_,?_⟩
  · rw [hx]
    funext i
    exact hv' i
  · rw [hy]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hw : w i = a i + b i := rfl
    linear_combination hw - hv' i
  · rw [hx, hk]
  · rintro rfl rfl h1
    apply ht _ h1
    ext
    simp [force]

end Cyclic
