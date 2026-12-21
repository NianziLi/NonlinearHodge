import NonlinearBKNMorphism.Geometry.Correspondence.CoordinateFields

/-!
# Real curvature in the harmonic equations

The two conjugations required below use only the real Lie subspace
of Hamiltonian fields and the action of its real normalizer. No
conjugation on all projectable fields is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]

/-- Conjugate expressions with a common pair of real components. -/
def Paired (p : L → Prop) (X Y : L) : Prop :=
  ∃ a b, p a ∧ p b ∧ X = a + Complex.I • b ∧ Y = a - Complex.I • b

namespace Paired

variable {k : Submodule ℝ L} {p q r : L → Prop} {X X' Y Y' : L}

theorem lie (h : Paired p X X') (e : Paired q Y Y')
    (hbr : ∀ a b, p a → q b → ⁅a,b⁆ ∈ k) :
    Paired (· ∈ k) ⁅X,Y⁆ ⁅X',Y'⁆ := by
  obtain ⟨a,b,ha,hb,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl,rfl⟩ := e
  refine ⟨⁅a,c⁆ - ⁅b,d⁆,⁅a,d⁆ + ⁅b,c⁆,k.sub_mem (hbr _ _ ha hc) (hbr _ _ hb hd),
    k.add_mem (hbr _ _ ha hd) (hbr _ _ hb hc),?_,?_⟩ <;>
    simp only [lie_add,add_lie,lie_sub,sub_lie,lie_smul,smul_lie,smul_smul,
      Complex.I_mul_I,neg_one_smul,smul_add,smul_sub] <;> abel

theorem sub (h : Paired (· ∈ k) X X') (e : Paired (· ∈ k) Y Y') :
    Paired (· ∈ k) (X-Y) (X'-Y') := by
  obtain ⟨a,b,ha,hb,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl,rfl⟩ := e
  exact ⟨a-c,b-d,k.sub_mem ha hc,k.sub_mem hb hd,by rw [smul_sub]; abel,by rw [smul_sub]; abel⟩

theorem neg_swap (h : Paired (· ∈ k) X (-X')) : Paired (· ∈ k) X' (-X) := by
  obtain ⟨a,b,ha,hb,rfl,he⟩ := h
  refine ⟨-a,b,k.neg_mem ha,hb,?_,by abel⟩
  rw [neg_eq_iff_eq_neg.mp he]
  abel

theorem zero_iff (h : Paired (· ∈ k) X X')
    (ht : ∀ z ∈ k, Complex.I • z ∈ k → z = 0) : X = 0 ↔ X' = 0 := by
  obtain ⟨a,b,ha,hb,rfl,rfl⟩ := h
  constructor
  · intro e
    have eq := ht b hb ((eq_neg_of_add_eq_zero_right e).symm ▸ k.neg_mem ha)
    simpa [eq] using e
  · intro e
    have eq := ht b hb ((sub_eq_zero.mp e) ▸ ha)
    simpa [eq] using e

end Paired

def Normalizes (k : Submodule ℝ L) (X : L) : Prop := ∀ y ∈ k, ⁅X,y⁆ ∈ k

variable {B : Type*} {A D φ ψ : B → L} {k : Submodule ℝ L}

/-- The real curvature is a bracket of the vertical Higgs generators.
The three flatness equations and the Higgs equations refer to genuine
brackets. -/
theorem real_curvature
    (ht : ∀ z ∈ k, Complex.I • z ∈ k → z = 0)
    (hc : ∀ a b, a ∈ k → b ∈ k → ⁅a,b⁆ ∈ k)
    (hn : ∀ a, Paired (Normalizes k) (A a) (D a))
    (hp : ∀ a, Paired (· ∈ k) (φ a) (-ψ a))
    (hD : ∀ a b, ⁅D a,D b⁆ = 0)
    (hφ : ∀ a b, ⁅φ a,φ b⁆ = 0)
    (hG : ∀ a b, ⁅D a,φ b⁆ = 0)
    (h₀ : ∀ a b, ⁅D a + ψ a,D b + ψ b⁆ = 0)
    (hT : ∀ a b, ⁅(A a + D a) + (φ a + ψ a),(A b + D b) + (φ b + ψ b)⁆ = 0)
    (a b : B) :
    ⁅A a + D a,A b + D b⁆ = -⁅φ a + ψ a,φ b + ψ b⁆ := by
  have hN : ∀ X Y, Normalizes k X → Y ∈ k → ⁅X,Y⁆ ∈ k := fun _ _ h e => h _ e
  have hψ (u v : B) : ⁅ψ u,ψ v⁆ = 0 := by
    have h := (((hp u).lie (hp v) hc).zero_iff ht).mp (hφ u v)
    rwa [neg_lie,lie_neg,neg_neg] at h
  have hz (u v : B) : ⁅A u,ψ v⁆ = 0 := by
    apply (((hn u).lie (hp v).neg_swap hN).zero_iff ht).mpr
    rw [lie_neg,hG,neg_zero]
  have hs : ⁅D a,ψ b⁆ = ⁅D b,ψ a⁆ := by
    have h := h₀ a b
    rw [add_lie,lie_add,lie_add,hD,hψ,zero_add,add_zero,← lie_skew (ψ a) (D b),← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have he : ⁅A a,φ b⁆ = ⁅A b,φ a⁆ := by
    apply sub_eq_zero.mp
    apply ((((hn a).lie (hp b) hN).sub ((hn b).lie (hp a) hN)).zero_iff ht).mpr
    rw [lie_neg,lie_neg,hs,sub_self]
  have h : ⁅A a + D a,φ b + ψ b⁆ = ⁅A b + D b,φ a + ψ a⁆ := by
    simp only [add_lie,lie_add,hG,hz,hs,he]
  have e := hT a b
  rw [add_lie,lie_add,lie_add (φ a + ψ a),h,← lie_skew (φ a + ψ a) (A b + D b)] at e
  exact eq_neg_of_add_eq_zero_left (by rw [← e]; abel)

end NonlinearBKNMorphism.Coupling.LocalField
