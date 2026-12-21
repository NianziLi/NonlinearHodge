import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-! # Common monodromy groups for composing admissible morphisms, §5.22 -/

noncomputable section
namespace NonlinearHodge.PaperGeometry.AdmissibleSpan

variable {Γ H K G : Type*} [Group Γ] [Group H] [Group K] [Group G]
  (σ : Γ →* H) (τ : Γ →* K) (p : H →* G) (q : K →* G)

def jointMonodromy : Γ →* H × K := σ.prod τ

/-- The middle-group equality locus is a subgroup even for a nonabelian target. -/
def agreement : Subgroup (H × K) where
  carrier := {x | p x.1 = q x.2}
  mul_mem' := by intro x y hx hy; change p (x.1*y.1) = q (x.2*y.2); rw [map_mul,map_mul,hx,hy]
  one_mem' := by change p 1 = q 1; simp
  inv_mem' := by intro x hx; change p x.1⁻¹ = q x.2⁻¹; rw [map_inv,map_inv,hx]

/-- No separation axiom on the Zariski topology is needed. The closed
equalizer is the inverse image of the algebraic diagonal. -/
theorem closure_le_agreement [TopologicalSpace (H × K)]
    (closed : IsClosed (agreement p q : Set (H × K))) (middle : p.comp σ = q.comp τ) :
    closure (Set.range (jointMonodromy σ τ)) ⊆ (agreement p q : Set (H × K)) := by
  apply closure_minimal _ closed
  rintro _ ⟨γ,rfl⟩
  exact DFunLike.congr_fun middle γ

variable (L : Subgroup (H × K))

def leftProjection : L →* H := (MonoidHom.fst H K).comp L.subtype
def rightProjection : L →* K := (MonoidHom.snd H K).comp L.subtype

def jointLift (mem : ∀ γ, jointMonodromy σ τ γ ∈ L) : Γ →* L :=
  (jointMonodromy σ τ).codRestrict L mem

/-- Algebraic-group image closedness and density of the original monodromy
give surjectivity of both projections of the joint group. -/
theorem projections_surjective [TopologicalSpace H] [TopologicalSpace K]
    (hσ : DenseRange σ) (hτ : DenseRange τ)
    (mem : ∀ γ, jointMonodromy σ τ γ ∈ L)
    (c₁ : IsClosed (Set.range (leftProjection L))) (c₂ : IsClosed (Set.range (rightProjection L))) :
    Function.Surjective (leftProjection L) ∧ Function.Surjective (rightProjection L) := by
  constructor
  · intro x
    have hsub : Set.range σ ⊆ Set.range (leftProjection L) := by
      rintro _ ⟨γ,rfl⟩
      exact ⟨jointLift σ τ L mem γ, rfl⟩
    exact closure_minimal hsub c₁ (hσ x)
  · intro x
    have hsub : Set.range τ ⊆ Set.range (rightProjection L) := by
      rintro _ ⟨γ,rfl⟩
      exact ⟨jointLift σ τ L mem γ, rfl⟩
    exact closure_minimal hsub c₂ (hτ x)

/-- This applies to the unipotent radical after the two reductive factors
have killed its projected images. -/
theorem radical_eq_bot (R : Subgroup L)
    (h₁ : R.map (leftProjection L) = ⊥) (h₂ : R.map (rightProjection L) = ⊥) :
    R = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hL : leftProjection L x ∈ R.map (leftProjection L) := ⟨x,hx,rfl⟩
  have hR : rightProjection L x ∈ R.map (rightProjection L) := ⟨x,hx,rfl⟩
  rw [h₁] at hL
  rw [h₂] at hR
  exact Subtype.ext (Prod.ext hL hR)

variable {P Q Y Z W : Type*} [Group P] [Group Q] [MulAction P Y] [MulAction G Z] [MulAction Q W]

/-- Equivariance of the composite is derived on the actual joint closure,
with the homomorphisms to its middle representation identified by density. -/
theorem composite_equivariant [TopologicalSpace (H × K)]
    (closure_eq : (L : Set (H × K)) = closure (Set.range (jointMonodromy σ τ)))
    (closed : IsClosed (agreement p q : Set (H × K))) (middle : p.comp σ = q.comp τ)
    (left : H →* P) (right : K →* Q) (f : Y → Z) (g : Z → W)
    (hf : ∀ a y, f (left a • y) = p a • f y)
    (hg : ∀ b z, g (q b • z) = right b • g z)
    (l : L) (y : Y) :
    (g ∘ f) (left (leftProjection L l) • y) =
      right (rightProjection L l) • (g ∘ f) y := by
  have ha : p l.val.1 = q l.val.2 :=
    closure_le_agreement σ τ p q closed middle (closure_eq ▸ l.property)
  change g (f (left l.val.1 • y)) = right l.val.2 • g (f y)
  rw [hf, ha, hg]

end NonlinearHodge.PaperGeometry.AdmissibleSpan
