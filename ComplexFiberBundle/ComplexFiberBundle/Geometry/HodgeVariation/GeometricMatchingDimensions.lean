import ComplexFiberBundle.Geometry.HodgeVariation.GeometricDimensionLayers

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {forget : X → Y} {r : Plots Y} {x y : X}

namespace ChartFamily
variable {X' Y' : Type*} [TopologicalSpace X'] {forget' : X' → Y'}
    {s : Plots Y'} (A : ChartFamily forget r) (B : ChartFamily forget' s)

/-- Coordinate regularity in the family quotient. -/
def Analytic (f : X → X') : Prop :=
  ∀ (C : GeometricChart r) (D : GeometricChart s) (p : C.D.Pts) (q : D.D.Pts),
    f (A.lift C p) = B.lift D q →
      ∃ g : Coord C.D.dim → Coord D.D.dim, g p.val = q.val ∧
        ContDiffAt ℝ ω g p.val ∧ ∀ᶠ z in 𝓝 p.val, ∃ (u : C.D.Pts) (v : D.D.Pts),
          u.val = z ∧ v.val = g z ∧ f (A.lift C u) = B.lift D v

variable {A B}

/-- The inverse equations on the actual quotient give the inverse
derivative in coordinates without any rank hypothesis. -/
theorem Analytic.comp_identity {f : X → X'} {g : X' → X}
    (inv : Function.LeftInverse g f)
    {C : GeometricChart r} {D : GeometricChart s} {p : C.D.Pts} {q : D.D.Pts}
    {a : Coord C.D.dim → Coord D.D.dim} {b : Coord D.D.dim → Coord C.D.dim}
    (ha : a p.val = q.val) (da : ContDiffAt ℝ ω a p.val) (db : ContDiffAt ℝ ω b q.val)
    (ea : ∀ᶠ z in 𝓝 p.val, ∃ (u : C.D.Pts) (v : D.D.Pts),
      u.val = z ∧ v.val = a z ∧ f (A.lift C u) = B.lift D v)
    (eb : ∀ᶠ z in 𝓝 q.val, ∃ (v : D.D.Pts) (u : C.D.Pts),
      v.val = z ∧ u.val = b z ∧ g (B.lift D v) = A.lift C u) :
    Function.LeftInverse (fderiv ℝ b q.val) (fderiv ℝ a p.val) := by
  have ta : Tendsto a (𝓝 p.val) (𝓝 q.val) := ha ▸ da.continuousAt.tendsto
  have e : b ∘ a =ᶠ[𝓝 p.val] id := by
    filter_upwards [ea,ta.eventually eb] with z h₁ h₂
    obtain ⟨u,v,rfl,hv,heu⟩ := h₁
    obtain ⟨v',u',hv',hu',hev⟩ := h₂
    have hm : v' = v := Subtype.ext (hv'.trans hv.symm)
    rw [hm,← heu,inv _] at hev
    exact hu'.symm.trans (congrArg Subtype.val ((A.embed C).injective hev.symm))
  have db' : DifferentiableAt ℝ b (a p.val) := by
    rw [ha]
    exact db.differentiableAt (by simp)
  have eq := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ db' (da.differentiableAt (by simp)),ha,fderiv_id] at eq
  exact fun v => congrArg (fun l : Coord C.D.dim →L[ℝ] Coord C.D.dim => l v) eq

theorem Analytic.same_dimension {f : X ≃ X'}
    (hf : A.Analytic B f) (hg : B.Analytic A f.symm)
    {C : GeometricChart r} {D : GeometricChart s} {p : C.D.Pts} {q : D.D.Pts}
    (h : f (A.lift C p) = B.lift D q) : C.D.dim = D.D.dim := by
  obtain ⟨a,ha,da,ea⟩ := hf C D p q h
  obtain ⟨b,hb,db,eb⟩ := hg D C q p (f.symm_apply_eq.mpr h.symm)
  have hx := Analytic.comp_identity f.left_inv ha da db ea eb
  have hy := Analytic.comp_identity f.right_inv hb db da eb ea
  let e := LinearEquiv.ofBijective (fderiv ℝ a p.val).toLinearMap ⟨hx.injective,hy.surjective⟩
  have e' := e.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ,← Module.finrank_mul_finrank ℝ ℂ (Coord D.D.dim)] at e'
  simpa only [Coord,Module.finrank_pi,Fintype.card_fin] using
    (Nat.eq_of_mul_eq_mul_left (by simp : 0 < Module.finrank ℝ ℂ) e')

theorem Analytic.layer_iff {f : X ≃ X'} (hf : A.Analytic B f)
    (hg : B.Analytic A f.symm) (n : ℕ) (x : X) :
    x ∈ A.layer n ↔ f x ∈ B.layer n := by
  constructor
  · rintro ⟨C,hC,p,rfl⟩
    obtain ⟨D,q,hq⟩ := B.cover (f (A.lift C p))
    exact ⟨D,(hf.same_dimension hg hq.symm).symm.trans hC,q,hq⟩
  · rintro ⟨D,hD,q,hq⟩
    obtain ⟨C,p,hp⟩ := A.cover x
    have h := (congrArg f hp).trans hq.symm
    exact ⟨C,(hf.same_dimension hg h).trans hD,p,hp⟩

end ChartFamily
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end