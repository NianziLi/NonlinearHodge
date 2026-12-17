import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameResolution

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.Energy.HiggsJets
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets

set_option maxHeartbeats 2400000

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

namespace Resolution

variable {J : FrameJet H} (B : Resolution J)

theorem derivative (x : X) (i : ι) (hi : x ∈ (j.e i).source) :
    DbarAt (B.a i) (j.e i x) (dZero P B.a i (j.e i x)) := by
  simp only [dZero,ite_eq_left ((j.e i).map_source hi)]
  exact dvalue_spec C.B _ _ (B.smooth x i hi)

theorem dZero_regular (x : X) :
    FormAt P star (dZero P B.a) x := by
  constructor
  · intro i hi l
    have h := dvalue_smooth C.B (B.a i) (j.e i x) (B.smooth x i hi) l
    apply h.congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hi)] with z hz
    simp only [dZero,ite_eq_left hz]
  · intro i k hi hk
    let τ := fun w => j.e k ((j.e i).symm w)
    let T := fun w => (P.adjoint.g i k ((j.e i).symm w)).toLinearMap
    have ht : DifferentiableAt ℂ τ (j.e i x) := j.compatible i k x hi hk
    have et : τ (j.e i x) = j.e k x := by
      dsimp only [τ]
      rw [(j.e i).left_inv hi]
    have h0 : DbarAt (B.a k) (τ (j.e i x)) (dZero P B.a k (j.e k x)) := by
      rw [et]
      exact B.derivative x k hk
    have hc : DbarAt (fun w => B.a k (τ w)) (j.e i x)
        (star (j.jac i k x) • dZero P B.a k (j.e k x)) := by
      intro l
      rw [map_smul]
      exact scalar_comp_hol (f := fun w => l (B.a k w)) (g := τ) (h0 l) ht
    have hT : ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
        DifferentiableAt ℂ (fun w => l (T w v)) (j.e i x) :=
      fun v l => P.adjoint.hol i k x hi hk v l
    have hd := hol_action C.B T (fun w => B.a k (τ w)) (j.e i x)
      (star (j.jac i k x) • dZero P B.a k (j.e k x)) hT hc
    have hr : DbarAt (J.r i k) (j.e i x) 0 := by
      intro l
      rw [map_zero]
      exact ScalarBar.ofHol (J.holOverlap x i k hi hk l)
    have he : B.a i =ᶠ[𝓝 (j.e i x)] (fun w => J.r i k w + T w (B.a k (τ w))) := by
      filter_upwards [near_coords j i x hi ((j.e k).open_source.mem_nhds hk)] with w hw
      have h := B.split _ i k ((j.e i).map_target hw.1) hw.2
      rw [(j.e i).right_inv hw.1] at h
      exact h
    have h := bar_congr (bar_add hr hd) he
    have eT : T (j.e i x) = (P.adjoint.g i k x).toLinearMap := by
      dsimp only [T]
      rw [(j.e i).left_inv hi]
    rw [zero_add,eT,map_smul] at h
    exact bar_unique (B.derivative x i hi) h

/-- The local Higgs velocity corrected into the smooth reference bundle. -/
def sectionVelocity (i : ι) (z : ℂ) :=
  if z ∈ (j.e i).target then J.ψ i z + ⁅H.phi i z,B.a i z⁆ else 0

theorem velocity_at (x : X) (i : ι) (hi : x ∈ (j.e i).source) :
    B.sectionVelocity i (j.e i x) = J.ψ i (j.e i x) + ⁅H.phi i (j.e i x),B.a i (j.e i x)⁆ :=
  ite_eq_left ((j.e i).map_source hi)

theorem velocity_near (x : X) (i : ι) (hi : x ∈ (j.e i).source) :
    B.sectionVelocity i =ᶠ[𝓝 (j.e i x)]
      (fun w => J.ψ i w + ⁅H.phi i w,B.a i w⁆) := by
  filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hi)] with z hz
  exact ite_eq_left hz

theorem velocity_regular (x : X) :
    FormAt P id B.sectionVelocity x := by
  constructor
  · intro i hi l
    have hd := smooth_action C.B (fun w => LieAlgebra.ad ℂ L (H.phi i w)) (B.a i) (j.e i x)
      (fun v m => (H.form.regular x).smooth i hi (rightTest m v)) (B.smooth x i hi) l
    apply ((J.smoothψ x i hi l).add hd).congr_of_eventuallyEq
    filter_upwards [B.velocity_near x i hi] with z hz
    rw [hz,map_add]
    rfl
  · intro i k hi hk
    rw [B.velocity_at x i hi,B.velocity_at x k hk,id_eq,map_add,smul_add,
      J.glue x i k hi hk,B.split x i k hi hk,lie_add,← add_assoc]
    congr 1
    rw [(H.form.regular x).glue i k hi hk,id_eq,smul_lie,P.adjoint.bracket i k x hi hk]

theorem closed (x : X) (i : ι) (hi : x ∈ (j.e i).source) :
    DbarAt (B.sectionVelocity i) (j.e i x)
      (-⁅dZero P B.a i (j.e i x),H.phi i (j.e i x)⁆) := by
  have hψ : DbarAt (J.ψ i) (j.e i x) 0 := by
    intro l
    rw [map_zero]
    exact ScalarBar.ofHol (J.hol x i hi l)
  have hd := hol_action C.B (fun w => LieAlgebra.ad ℂ L (H.phi i w)) (B.a i) (j.e i x)
    (dZero P B.a i (j.e i x)) (fun v l => H.hol x i hi (rightTest l v))
    (B.derivative x i hi)
  have h := bar_congr (bar_add hψ hd) (B.velocity_near x i hi)
  rw [zero_add] at h
  rw [flip_lie]
  exact h

def cycle : Cycle H where
  val := (dZero P B.a,B.sectionVelocity)
  offB i z hz := by simp only [dZero,ite_eq_right hz]
  offF i z hz := by simp only [sectionVelocity,ite_eq_right hz]
  good x := ⟨B.dZero_regular x,B.velocity_regular x,B.closed x⟩

end Resolution
end ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets
end
