import Pair
namespace Cyclic.Bin
open Matrix

abbrev Doub (n : ℕ) := Side n ⊕ Side n
abbrev Plus (I : Type) := I ⊕ Unit
abbrev Big (n : ℕ) := Plus (Doub n)
def last {I : Type} : Plus I := Sum.inr ()

variable {n : ℕ}
def fstIdx (n : ℕ) : Doub n := Sum.inr (Sum.inl 0)

def T (a : Data n) := fromBlocks a.A 0 0 a.A
def V (a : Data n) := fromBlocks 0 a.Aᵀ (prior a.Aᵀ) 0
def B (a : Data n) := fromBlocks a.Q a.R (later a.W) a.G
def M (a : Data n) : Matrix (Doub n) (Doub n) ℤ :=
  fromBlocks 1 (T a) (V a) (B a)
def forceCol (a : Data n) : Doub n → ℤ :=
  Sum.elim 0 (pair (a.Q *ᵥ pin 1) 0)

def testRow (n : ℕ) : Doub n → ℤ := Pi.single (fstIdx n) 1

def border {I : Type} {R : Type} [Zero R] (M : Matrix I I R) (g q : I → R) :
    Matrix (Plus I) (Plus I) R :=
  fromBlocks M (replicateCol Unit g) (replicateRow Unit q) 0

def openChain (a : Data n) : Matrix (Big n) (Big n) ℤ :=
  border (M a) (forceCol a) (testRow n)

def four (w x y z : Vec n) := Sum.elim (pair w x) (pair y z)

theorem border_apply {I : Type} [Fintype I] (N : Matrix I I ℤ) (g q u : I → ℤ) (t : ℤ) :
    border N g q *ᵥ Sum.elim u (fun _ => t) =
      Sum.elim (N *ᵥ u + t • g) (fun _ => q ⬝ᵥ u) := by
  rw [border,fromBlocks_mulVec]
  change Sum.elim (N *ᵥ u + replicateCol Unit g *ᵥ (fun _ => t))
    (replicateRow Unit q *ᵥ u + 0 *ᵥ (fun _ => t)) = _
  rw [zero_mulVec,add_zero]
  have h : replicateCol Unit g *ᵥ (fun _ => t) = t • g := by
    ext i
    simp [mulVec,dotProduct,mul_comm]
  rw [h]
  rfl

theorem act (a : Data n) (x y v w : Vec n) (t : ℤ) :
    openChain a *ᵥ Sum.elim (four x y v w) (fun _ => t) =
      Sum.elim (four (x + a.A *ᵥ v) (y + a.A *ᵥ w)
       (a.Aᵀ *ᵥ y + (a.Q *ᵥ v + a.R *ᵥ w) + a.Q *ᵥ pin t)
       (turn (a.Aᵀ *ᵥ x) + (a.W *ᵥ turn v + a.G *ᵥ w))) (fun _ => v 0) := by
  have hq : t • (a.Q *ᵥ pin 1) = a.Q *ᵥ pin t := by
    rw [← mulVec_smul]
    apply congrArg a.Q.mulVec
    funext i
    rw [Pi.smul_apply,smul_eq_mul,pin,pin,Pi.single_apply,Pi.single_apply]
    split <;> simp
  rw [openChain,border_apply,M,fromBlocks_mulVec,testRow,single_dotProduct, one_mul]
  change Sum.elim
    (Sum.elim (1 *ᵥ pair x y + T a *ᵥ pair v w)
      (V a *ᵥ pair x y + B a *ᵥ pair v w) + t • forceCol a)
    (fun _ => v 0) = _
  rw [one_mulVec,T,V,B,fromBlocks_mulVec,fromBlocks_mulVec,fromBlocks_mulVec]
  simp only [Function.comp_def,pair,Sum.elim_inl,Sum.elim_inr,zero_mulVec,add_zero,
    zero_add, prior_apply,later_apply]
  funext i
  rcases i with ((i|i)|i)
  · cases i <;> simp [four,forceCol,pair]
  · cases i with
    | inl j =>
      change _ + (t • (a.Q *ᵥ pin 1)) j = _
      rw [hq]
      rfl
    | inr j => simp [four,forceCol,pair]
  · rfl

variable {a : Data n}
theorem seam_system (ea : Identities a) (p q f g : Vec n) (k : ℤ) :
    ∃ u : Big n → ℤ,
      openChain a *ᵥ u = Sum.elim (four p q f g) (fun _ => k) ∧
      (p=0 → q=0 → f=0 → g=0 → k=1 → u last = (a.D^2)^(n+1)-1) := by
  obtain ⟨v,w,t,hv,hw,hk,ht⟩ :=
    paired ea (f - a.Aᵀ *ᵥ q) (g - turn (a.Aᵀ *ᵥ p)) k
  let x := p - a.A *ᵥ v
  let y := q - a.A *ᵥ w
  have hx : a.Aᵀ *ᵥ x = a.Aᵀ *ᵥ p - a.D • v := by
    dsimp only [x]
    rw [mulVec_sub,mulVec_mulVec,ea.gram,smul_mulVec_assoc,one_mulVec]
  have hy : a.Aᵀ *ᵥ y = a.Aᵀ *ᵥ q - a.D • w := by
    dsimp only [y]
    rw [mulVec_sub,mulVec_mulVec,ea.gram,smul_mulVec_assoc,one_mulVec]
  have hs : turn (a.Aᵀ *ᵥ x) = turn (a.Aᵀ *ᵥ p) - a.D • turn v := by
    rw [hx]
    rfl
  rw [jump,sub_mulVec,smul_mulVec_assoc,one_mulVec] at hv
  rw [leap,sub_mulVec,smul_mulVec_assoc,one_mulVec] at hw
  refine ⟨Sum.elim (four x y v w) (fun _ => t),?_,?_⟩
  · rw [act,hk,hy,hs,show x + a.A *ᵥ v = p from sub_add_cancel ..,
      show y + a.A *ᵥ w = q from sub_add_cancel ..]
    apply congrArg (fun z => Sum.elim z (fun _ : Unit => k))
    apply congrArg₂ (four p q)
    · rw [eq_sub_iff_add_eq] at hv
      rw [←hv]
      abel
    · rw [eq_sub_iff_add_eq] at hw
      rw [←hw]
      abel
  · rintro rfl rfl rfl rfl h1
    apply ht _ _ h1
    · simp
    · ext
      simp [turn]

theorem seam_det (ea : Identities a) : IsUnit (openChain a).det := by
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_surjective_iff_isUnit.mp
  intro u
  obtain ⟨v,hv,_⟩ := seam_system ea
    (fun i => u (Sum.inl (Sum.inl (Sum.inl i))))
    (fun i => u (Sum.inl (Sum.inl (Sum.inr i))))
    (fun i => u (Sum.inl (Sum.inr (Sum.inl i))))
    (fun i => u (Sum.inl (Sum.inr (Sum.inr i)))) (u last)
  refine ⟨v,hv.trans ?_⟩
  funext i
  rcases i with (((i|i)|(i|i))|i) <;> rfl

theorem hitting (ea : Identities a) :
    ∃ v : Doub n → ℤ, M a *ᵥ v + ((a.D^2)^(n+1)-1) • forceCol a = 0 ∧
      testRow n ⬝ᵥ v = 1 := by
  obtain ⟨u,hu,ht⟩ := seam_system ea 0 0 0 0 1
  let v : Doub n → ℤ := u ∘ Sum.inl
  have hh : u = Sum.elim v (fun _ => (a.D^2)^(n+1)-1) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact ht rfl rfl rfl rfl rfl
  rw [hh,openChain,border_apply] at hu
  refine ⟨v,?_,congrFun hu last⟩
  funext i
  have e := congrFun hu (Sum.inl i)
  rcases i with ((i|i)|(i|i)) <;> exact e

end Cyclic.Bin
