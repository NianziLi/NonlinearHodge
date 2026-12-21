import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections

/-!
Li–Sheng, arXiv 2602.13838v3, Proposition 5.23(i), the joint monodromy
closure in the proof of `prop:flat_is_monodromy_associated`.

We use Definition 5.20's faithful matrix presentations. The product has
all the coordinates of both factors, with the Zariski closure given by
polynomials in those coordinates jointly. The unipotent radical criterion
is the one in Definition 5.20 applied to this product presentation.
The radical of the identity component is characteristic there and hence
normal in the whole group, as required by that criterion.
-/

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles

open NzLean.NonlinearHarmonicMetrics.Definition520
open AffineCoordinates

universe u

/-- Nilpotence of the difference from the identity in the block diagonal
endomorphism algebra of the two faithful representations. -/
def IsProductUnipotent {n m : ℕ} (g : LinearUnits n × LinearUnits m) : Prop :=
  ∃ k : ℕ, ((g.1.val,g.2.val) - 1) ^ k = 0

private theorem unipotent_projections {n m : ℕ} {g : LinearUnits n × LinearUnits m}
    (h : IsProductUnipotent g) :
    NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent g.1 ∧
    NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent g.2 := by
  obtain ⟨k,hk⟩ := h
  constructor
  · have e := congrArg (MonoidHom.fst (Module.End ℂ (Fin n → ℂ))
      (Module.End ℂ (Fin m → ℂ))) hk
    rw [map_pow] at e
    exact ⟨k,e⟩
  · have e := congrArg (MonoidHom.snd (Module.End ℂ (Fin n → ℂ))
      (Module.End ℂ (Fin m → ℂ))) hk
    rw [map_pow] at e
    exact ⟨k,e⟩

/-- The connected closed normal unipotent subgroup criterion for
triviality of the unipotent radical of the identity component, in the
faithful product presentation. Connectedness uses the ordinary complex
topology on the entries, as in `TrivialUnipotentRadical`. -/
def TrivialProductUnipotentRadical {n m : ℕ}
    (J : Set (LinearUnits n × LinearUnits m)) : Prop :=
  ∀ U : Subgroup (LinearUnits n × LinearUnits m),
    (U : Set (LinearUnits n × LinearUnits m)) ⊆ J →
    productZarClosure (U : Set (LinearUnits n × LinearUnits m)) =
      (U : Set (LinearUnits n × LinearUnits m)) →
    IsConnected (productEntries '' (U : Set (LinearUnits n × LinearUnits m))) →
    (∀ g ∈ J, ∀ h ∈ U, g * h * g⁻¹ ∈ U) →
    (∀ h ∈ U, IsProductUnipotent h) →
    ∀ h ∈ U, h = 1

/-- A coordinate image inherits connectedness and normality. For a
Zariski closed unipotent image the endpoint reductivity criterion then
forces every element of the image to be the identity. -/
private theorem trivial_projection {H I : Type} [Group H] {n : ℕ}
    (c : H → I → ℂ) (U : Subgroup H) {J : Set H}
    (hsub : (U : Set H) ⊆ J) (hc : IsConnected (c '' (U : Set H)))
    (hn : ∀ g ∈ J, ∀ h ∈ U, g * h * g⁻¹ ∈ U)
    (f : H →* LinearUnits n) (k : Slot n → I)
    (he : ∀ x : H, entries (f x) = (fun i => c x (k i)))
    (hclosed : f '' (U : Set H) = zarClosure (f '' (U : Set H)))
    (hu : ∀ x ∈ U, NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent (f x))
    (hr : TrivialUnipotentRadical (f '' J)) : ∀ x ∈ U, f x = 1 := by
  intro x hx
  refine hr (U.map f) ?_ hclosed.symm ?_ ?_ ?_ (f x) ⟨x,hx,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hsub hy,rfl⟩
  · let r : (I → ℂ) → Slot n → ℂ := fun z i => z (k i)
    have hcont : Continuous r := continuous_pi (fun i => continuous_apply (k i))
    have hconn := hc.image r hcont.continuousOn
    change IsConnected ((entries (n := n)) '' (f '' (U : Set H)))
    rw [Set.image_image] at hconn ⊢
    have e : (fun y : H => entries (f y)) = (fun y => r (c y)) := funext he
    change IsConnected ((fun y : H => entries (f y)) '' (U : Set H))
    rw [e]
    exact hconn
  · rintro _ ⟨g,hg,rfl⟩ _ ⟨y,hy,rfl⟩
    refine ⟨g * y * g⁻¹,hn g hg y hy,?_⟩
    rw [map_mul, map_mul, map_inv]
  · rintro _ ⟨y,hy,rfl⟩
    exact hu y hy

/-- The two projections have trivial common kernel. Their images of
every closed unipotent subgroup are closed by the affine projection
theorem, which also applies to disconnected ambient groups. -/
theorem product_radical_of_reductive_images {n m : ℕ}
    (J : Set (LinearUnits n × LinearUnits m))
    (h₁ : TrivialUnipotentRadical (Prod.fst '' J))
    (h₂ : TrivialUnipotentRadical (Prod.snd '' J)) :
    TrivialProductUnipotentRadical J := by
  intro U hsub hclosed hconn hnormal hunip x hx
  obtain ⟨hp,hq⟩ := matrix_subgroup_projections U
  rw [hclosed] at hp hq
  have hleft := trivial_projection (J := J) productEntries U hsub hconn hnormal
    (MonoidHom.fst (LinearUnits n) (LinearUnits m)) Sum.inl (fun _ => rfl)
    hp (fun g hg => (unipotent_projections (hunip g hg)).1) h₁
  have hright := trivial_projection (J := J) productEntries U hsub hconn hnormal
    (MonoidHom.snd (LinearUnits n) (LinearUnits m)) Sum.inr (fun _ => rfl)
    hq (fun g hg => (unipotent_projections (hunip g hg)).2) h₂
  exact Prod.ext (hleft x hx) (hright x hx)

variable {B : KahlerBase.{u}} (X₁ X₂ : ReductiveOfKahlerType B)

/-- The paired representation of the common based fundamental group. -/
def pairedMonodromy : B.PiOne →* LinearUnits X₁.G.n × LinearUnits X₂.G.n :=
  (X₁.G.subgroup.subtype.comp X₁.ρ).prod (X₂.G.subgroup.subtype.comp X₂.ρ)

/-- The subgroup whose carrier is the joint polynomial Zariski closure. -/
def jointMonodromyClosure : Subgroup (LinearUnits X₁.G.n × LinearUnits X₂.G.n) :=
  productClosureSubgroup (pairedMonodromy X₁ X₂).range

/-- Proposition 5.23(i), the two projection equalities and triviality of
Ru(J°). The right sides of the projection equalities are exactly the
closures occurring in the two `ReductiveRep` hypotheses of Definition 5.20. -/
theorem joint_monodromy_projections_and_radical :
    let J := (jointMonodromyClosure X₁ X₂ :
      Set (LinearUnits X₁.G.n × LinearUnits X₂.G.n))
    Prod.fst '' J = zarClosure (Set.range (fun γ : B.PiOne => (X₁.ρ γ).1)) ∧
    Prod.snd '' J = zarClosure (Set.range (fun γ : B.PiOne => (X₂.ρ γ).1)) ∧
    TrivialProductUnipotentRadical J := by
  let D := (pairedMonodromy X₁ X₂).range
  have imageRange {A C : Type} (f : B.PiOne → A) (p : A → C) :
      p '' Set.range f = Set.range (fun γ => p (f γ)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
      exact ⟨γ,rfl⟩
    · rintro _ ⟨γ,rfl⟩
      exact ⟨f γ,⟨γ,rfl⟩,rfl⟩
  have h₁ : Prod.fst '' (D : Set (LinearUnits X₁.G.n × LinearUnits X₂.G.n)) =
      Set.range (fun γ : B.PiOne => (X₁.ρ γ).1) := by
    change Prod.fst '' Set.range (pairedMonodromy X₁ X₂) = _
    exact imageRange (pairedMonodromy X₁ X₂) Prod.fst
  have h₂ : Prod.snd '' (D : Set (LinearUnits X₁.G.n × LinearUnits X₂.G.n)) =
      Set.range (fun γ : B.PiOne => (X₂.ρ γ).1) := by
    change Prod.snd '' Set.range (pairedMonodromy X₁ X₂) = _
    exact imageRange (pairedMonodromy X₁ X₂) Prod.snd
  obtain ⟨hp,hq⟩ := matrix_subgroup_projections D
  rw [h₁] at hp
  rw [h₂] at hq
  refine ⟨hp,hq,product_radical_of_reductive_images
    (productZarClosure (D : Set (LinearUnits X₁.G.n × LinearUnits X₂.G.n))) ?_ ?_⟩
  · rw [hp]
    exact X₁.reductive
  · rw [hq]
    exact X₂.reductive

private theorem endpoint_closure_subset (X : ReductiveOfKahlerType B) :
    zarClosure (Set.range (fun γ : B.PiOne => (X.ρ γ).1)) ⊆
      (X.G.subgroup : Set (LinearUnits X.G.n)) := by
  intro g hg
  have h : g ∈ zarClosure (X.G.subgroup : Set (LinearUnits X.G.n)) := by
    intro p hp
    refine hg p ?_
    rintro _ ⟨γ,rfl⟩
    exact hp _ (X.ρ γ).2
  rw [X.G.closed] at h
  exact h

/-- Computing in the ambient general linear groups introduces no points
outside the prescribed product of the two algebraic structure groups. -/
theorem joint_monodromy_in_product (g : LinearUnits X₁.G.n × LinearUnits X₂.G.n)
    (hg : g ∈ jointMonodromyClosure X₁ X₂) :
    g.1 ∈ X₁.G.subgroup ∧ g.2 ∈ X₂.G.subgroup := by
  obtain ⟨hp,hq,_⟩ := joint_monodromy_projections_and_radical X₁ X₂
  constructor
  · apply endpoint_closure_subset X₁
    rw [← hp]
    exact ⟨g,hg,rfl⟩
  · apply endpoint_closure_subset X₂
    rw [← hq]
    exact ⟨g,hg,rfl⟩

end ComplexFiberBundle.Geometry.FlatBundles

end