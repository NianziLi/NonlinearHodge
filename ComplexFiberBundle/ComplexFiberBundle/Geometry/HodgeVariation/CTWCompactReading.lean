import ComplexFiberBundle.Geometry.HodgeVariation.CTWLiftFamily
import ComplexFiberBundle.Geometry.HodgeVariation.CartanCTWAdjoint
import ComplexFiberBundle.Geometry.HodgeVariation.CompactFrameChange
import ComplexFiberBundle.Geometry.HodgeVariation.CartanRealAlgebra

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {L : ComplexLieChart e} {K : Subgroup G}
variable {P E S ι κ κ₀ Q D ν U : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {C : Charts S (Fin 2 → ℝ) κ₀}
  {B : Atlas Q D S G ν} {u : FixedTensor ι E (Coord d)}
local notation "Λ" => LieCharts.ofComplex e L
local notation "H" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)

omit [T2Space G] [ConnectedSpace G] in
private theorem adjoint_transport {Z η : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {H₀ : Charts G Z η} {e₀ : η} (sc : ComplexSemisimple H₀ e₀)
    {g h : G} (σ : Z → Z)
    (ht : ∀ u, σ (adjointAt H₀ e₀ (g⁻¹ * h) u) = adjointAt H₀ e₀ (g⁻¹ * h) (σ u))
    (v : Z) : adjointAt H₀ e₀ g (σ (adjointAt H₀ e₀ g⁻¹ v)) =
      adjointAt H₀ e₀ h (σ (adjointAt H₀ e₀ h⁻¹ v)) := by
  have hm := ht (adjointAt H₀ e₀ h⁻¹ v)
  rw [sc.adjoint_product,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (adjointAt H₀ e₀ h) (adjointAt H₀ e₀ h⁻¹),
    ← sc.adjoint_product,mul_inv_cancel,sc.adjoint_unit,ContinuousLinearMap.id_apply] at hm
  rw [hm,← ContinuousLinearMap.comp_apply,← sc.adjoint_product,
    mul_inv_cancel,sc.adjoint_unit,ContinuousLinearMap.id_apply]

private theorem compact_frame_value (pr : Principal B C H)
    (ss : SemisimpleGroup G) (σ : Isom.Cartan L K)
    {R : Set Q} (hr : Isom.Reduction B K R)
    {x : Q} {g h : G} (hg : B.R g x ∈ R) (hh : B.R h x ∈ R) (v : Coord d) :
    cartanFrame ss σ g v = adjointAt H 1 h (σ.adjoint (adjointAt H 1 h⁻¹ v)) := by
  let sc := LieCharts.complexSemisimple Λ ss
  have hk := FramedAtlas.relative_compact pr hr hg hh
  obtain ⟨_,T,hs,_,_,_,_,_,_,_,_,ht⟩ := FramedAtlas.cartan_real_algebra σ ss
  refine adjoint_transport (g := g) (h := h) sc σ.adjoint ?_ v
  intro w
  exact ((hs _).symm.trans (congrArg Neg.neg (ht _ hk w))).trans
    (((adjointAt H 1 (g⁻¹ * h)).map_neg (T w)).symm.trans
      (congrArg (adjointAt H 1 (g⁻¹ * h)) (hs _)))

/-- Local smooth multipliers into the very same reductions as the
moving solutions determine a single adjoint field on central sections.
No joint regularity of the lifts is used. -/
theorem pullback_compact_field (pr : Principal B C H)
    (ss : SemisimpleGroup G) (σ : Isom.Cartan L K)
    (W : FramedAtlas A j H u) (f : U → P ≃ₜ Q) (R : U → Set Q)
    (hR : ∀ᶠ y in 𝓝 0, Isom.Reduction B K (R y))
    (he : ∀ᶠ y in 𝓝 0, ∀ x g, f y (A.R g x) = B.R g (f y x))
    (hsm : ∀ i z, z ∈ (j.e i).target →
      ∃ g : U × ℂ → G, ProductChart.Into H g (0,z) ∧
        ∀ᶠ p in 𝓝 ((0:U),z), f p.1 (A.R (g p) (W.σ i p.2)) ∈ R p.1) :
    ∃ τ : U → κ → ℂ → Coord d →ₛₗ[starRingEnd ℂ] Coord d,
    (∀ i z, z ∈ (j.e i).target → ∀ᶠ p in 𝓝 ((0:U),z),
      ∃ r : G, f p.1 (A.R r (W.σ i p.2)) ∈ R p.1 ∧ ∀ v,
        τ p.1 i p.2 v = adjointAt H 1 r (σ.adjoint (adjointAt H 1 r⁻¹ v))) ∧
    (∀ i z, z ∈ (j.e i).target →
      ∃ g : U × ℂ → G, ProductChart.Into H g (0,z) ∧
        ∀ᶠ p in 𝓝 ((0:U),z), ∀ v,
          τ p.1 i p.2 v = adjointAt H 1 (g p) (σ.adjoint (adjointAt H 1 (g p)⁻¹ v))) := by
  classical
  let good := fun y i z r => f y (A.R r (W.σ i z)) ∈ R y
  let r := fun y i z => if h : ∃ g, good y i z g then h.choose else 1
  have hgood (y i z) {g} (hg : good y i z g) : good y i z (r y i z) := by
    unfold r
    split
    · rename_i h
      exact h.choose_spec
    · rename_i h
      exact False.elim (h ⟨g,hg⟩)
  refine ⟨fun y i z => cartanFrame ss σ (r y i z),?_,?_⟩
  · intro i z hz
    obtain ⟨g,_,hg⟩ := hsm i z hz
    filter_upwards [hg] with p hp
    exact ⟨r p.1 i p.2,hgood p.1 i p.2 hp,fun _ => rfl⟩
  · intro i z hz
    obtain ⟨g,hd,hg⟩ := hsm i z hz
    refine ⟨g,hd,?_⟩
    have ht : Tendsto (Prod.fst : U × ℂ → U) (𝓝 (0,z)) (𝓝 0) :=
      continuous_fst.continuousAt
    filter_upwards [hg,ht.eventually hR,ht.eventually he] with p hp hr heq
    have hp' : f p.1 (A.R (r p.1 i p.2) (W.σ i p.2)) ∈ R p.1 := hgood p.1 i p.2 hp
    rw [heq] at hp hp'
    exact compact_frame_value pr ss σ hr hp' hp

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
