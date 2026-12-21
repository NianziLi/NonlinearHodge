import Mathlib.Topology.Algebra.Group.Basic
import NonlinearBKNMorphism.Geometry.Suspension.Suspension
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Reduction of the suspended principal bundle by an equivariant orbit map -/

noncomputable section
namespace NonlinearHodge.PaperGeometry.HarmonicReduction

variable {Γ G E M : Type*} [Group Γ] [Group G] [MulAction Γ E] [MulAction G M]
    (ρ : Γ →* G) (ω : M)

/-- A lift of the harmonic map's value to a frame. The stabilizer of the
model metric acts on these frames by right translation. -/
abbrev Frame (h : E → M) (x : E) := {g : G // g • ω = h x}

def translate {h : E → M} {x : E} (u : Frame (G := G) ω h x) (k : MulAction.stabilizer G ω) :
    Frame (G := G) ω h x :=
  ⟨u.val * k.val, by rw [mul_smul, k.property, u.property]⟩

theorem existsUnique_translation {h : E → M} {x : E} (u v : Frame (G := G) ω h x) :
    ∃! k : MulAction.stabilizer G ω, translate ω u k = v := by
  let k : MulAction.stabilizer G ω :=
    ⟨u.val⁻¹ * v.val, by
      change (u.val⁻¹ * v.val) • ω = ω
      rw [mul_smul]
      exact (congrArg (u.val⁻¹ • ·) (v.property.trans u.property.symm)).trans (inv_smul_smul _ _)⟩
  refine ⟨k, Subtype.ext (by simp [translate,k]), ?_⟩
  intro k' hk'
  apply Subtype.ext
  have he := congrArg Subtype.val hk'
  change u.val * k'.val = v.val at he
  exact (eq_inv_mul_iff_mul_eq.mpr he)

theorem nonempty_frame_iff {h : E → M} (x : E) :
    Nonempty (Frame (G := G) ω h x) ↔ h x ∈ MulAction.orbit G ω :=
  ⟨fun ⟨u⟩ => ⟨u.val, u.property⟩, fun ⟨g, hg⟩ => ⟨⟨g, hg⟩⟩⟩

variable (h : E → M)
  (equivariant : ∀ (γ : Γ) x, h (γ • x) = ρ γ • h x)

/-- The change of lift of the base transports the metric-adapted frames. -/
def deckFrame (γ : Γ) {x : E} (u : Frame (G := G) ω h x) : Frame (G := G) ω h (γ • x) :=
  ⟨ρ γ * u.val, by rw [mul_smul, u.property, equivariant]⟩

theorem deckFrame_translate (γ : Γ) {x : E} (u : Frame (G := G) ω h x)
    (k : MulAction.stabilizer G ω) :
    deckFrame ρ ω h equivariant γ (translate ω u k) =
      translate ω (deckFrame ρ ω h equivariant γ u) k := by
  apply Subtype.ext
  exact (mul_assoc _ _ _).symm

section Quotient

local notation "Principal" => @Suspension.Total Γ E G _ _ (MulAction.compHom G ρ)

/-- The subset of the actual suspended principal bundle defined by the
orbit map. Its definition is independent of every choice of representatives. -/
def reduced : Set (Principal) :=
  { q : Principal | Quotient.liftOn q (fun r : E × G => r.2 • ω = h r.1) (by
    intro a b hab
    obtain ⟨γ, hγ⟩ := hab
    change (γ • b.1, ρ γ * b.2) = a at hγ
    subst a
    change ((ρ γ * b.2) • ω = h (γ • b.1)) = (b.2 • ω = h b.1)
    rw [equivariant, mul_smul]
    exact propext (MulAction.injective (ρ γ)).eq_iff) }

@[simp] theorem class_mem_reduced (x : E) (g : G) :
    (Quotient.mk _ (x,g) : Principal) ∈ reduced ρ ω h equivariant ↔
      g • ω = h x := Iff.rfl

/-- Over every lift of a base point all reduced frames are obtained
uniquely from any one of them by an element of the metric stabilizer. -/
theorem reduction_over_lift (inOrbit : ∀ x, h x ∈ MulAction.orbit G ω) (x : E) :
    ∃ u : Frame (G := G) ω h x, (Quotient.mk _ (x,u.val) : Principal) ∈
      reduced ρ ω h equivariant ∧
      ∀ v : Frame (G := G) ω h x, ∃! k : MulAction.stabilizer G ω, translate ω u k = v := by
  obtain ⟨u⟩ := (nonempty_frame_iff ω x).2 (inOrbit x)
  exact ⟨u, u.property, existsUnique_translation ω u⟩

variable (H : E → G ⧸ MulAction.stabilizer G ω)
  (hH : ∀ (γ : Γ) x, H (γ • x) = ρ γ • H x)

/-- Applying the orbit map to the harmonic map into G/K produces the
equivariant family of model metrics on the cover. -/
def family (x : E) : M := MulAction.ofQuotientStabilizer G ω (H x)

include hH in
theorem family_equivariant (γ : Γ) (x : E) :
    family ω H (γ • x) = ρ γ • family ω H x := by
  unfold family
  rw [hH, MulAction.ofQuotientStabilizer_smul]

def reductionOfCosetMap : Set Principal :=
  reduced ρ ω (family ω H) (family_equivariant ρ ω H hH)

/-- The reduction cut out by the metric orbit is exactly the pullback
of the principal quotient map along H, in every suspended frame. -/
theorem mem_reductionOfCosetMap_iff (x : E) (g : G) :
    (Quotient.mk _ (x,g) : Principal) ∈ reductionOfCosetMap ρ ω H hH ↔
      QuotientGroup.mk g = H x := by
  change g • ω = MulAction.ofQuotientStabilizer G ω (H x) ↔ _
  rw [← MulAction.ofQuotientStabilizer_mk G ω g]
  exact (MulAction.injective_ofQuotientStabilizer G ω).eq_iff

theorem coset_reduction_over_lift (x : E) :
    ∃ u : Frame (G := G) ω (family ω H) x,
      (Quotient.mk _ (x,u.val) : Principal) ∈ reductionOfCosetMap ρ ω H hH ∧
      ∀ v : Frame (G := G) ω (family ω H) x,
        ∃! k : MulAction.stabilizer G ω, translate ω u k = v :=
  reduction_over_lift ρ ω _ (family_equivariant ρ ω H hH)
    (fun y => MulAction.ofQuotientStabilizer_mem_orbit G ω (H y)) x

end Quotient

section Trivialization

variable {U : Type*} [TopologicalSpace U] [TopologicalSpace G] [IsTopologicalGroup G]
variable (m : U → M) (u : U → G) (hu : Continuous u) (lifted : ∀ x, u x • ω = m x)

def inCoordinates (a : {a : U × G // a.2 • ω = m a.1}) : U × MulAction.stabilizer G ω :=
  (a.val.1, ⟨(u a.val.1)⁻¹ * a.val.2, by
    change ((u a.val.1)⁻¹ * a.val.2) • ω = ω
    rw [mul_smul]
    exact (congrArg ((u a.val.1)⁻¹ • ·) (a.property.trans (lifted a.val.1).symm)).trans
      (inv_smul_smul _ _)⟩)

def fromCoordinates (b : U × MulAction.stabilizer G ω) : {a : U × G // a.2 • ω = m a.1} :=
  ⟨(b.1, u b.1 * b.2.val), by
    change (u b.1 * b.2.val) • ω = m b.1
    rw [mul_smul, b.2.property, lifted]⟩

/-- A continuous local lift of the symmetric-space map gives a product
chart on its reduction by the metric stabilizer. -/
def frameChart :
    {a : U × G // a.2 • ω = m a.1} ≃ₜ U × MulAction.stabilizer G ω where
  toFun := inCoordinates ω m u lifted
  invFun := fromCoordinates ω m u lifted
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change u a.val.1 * ((u a.val.1)⁻¹ * a.val.2) = a.val.2
      simp
  right_inv b := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (u b.1)⁻¹ * (u b.1 * b.2.val) = b.2.val
      simp
  continuous_toFun := continuous_subtype_val.fst.prodMk
    (((hu.comp continuous_subtype_val.fst).inv.mul continuous_subtype_val.snd).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    ((hu.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end Trivialization
end NonlinearHodge.PaperGeometry.HarmonicReduction
