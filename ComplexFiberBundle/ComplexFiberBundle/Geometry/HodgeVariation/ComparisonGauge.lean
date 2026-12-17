import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRelativeHiggs

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison



open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
namespace Isom

variable {P Q R S T G E F D ι ν ξ Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [TopologicalSpace S] [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A bundle coordinate change on different total spaces carrying
the full complex structure and the Higgs tensor. -/
def tensor (A : Atlas P E S G ι) (B : Atlas Q F S G ν)
    (u : FixedTensor ι E Z) (v : FixedTensor ν F Z) (e : P ≃ₜ Q) : Prop :=
  ∀ i j x, x ∈ (A.c i).target → e ((A.c i).symm x) ∈ (B.c j).source →
    let f := fun y => B.c j (e ((A.c i).symm y))
    ContDiffAt ℝ ∞ f x ∧ ∀ w, fderiv ℝ f x (u.J i x w) = v.J j (f x) (fderiv ℝ f x w) ∧
      u.Φ i x w = v.Φ j (f x) (fderiv ℝ f x w)

def gauge (A : Atlas P E S G ι) (B : Atlas Q F S G ν)
    (u : FixedTensor ι E Z) (v : FixedTensor ν F Z) : Prop :=
  ∃ e : P ≃ₜ Q, (∀ p, B.π (e p) = A.π p) ∧ (∀ p r, e (A.R r p) = B.R r (e p)) ∧
    tensor A B u v e ∧ tensor B A v u e.symm

variable {A : Atlas P E S G ι} {B : Atlas Q F S G ν} {C : Atlas R D S G ξ}
    {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {w : FixedTensor ξ D Z}

theorem gauge_self (u v : FixedTensor ι E Z) : gauge A A u v ↔ gaugeIso A u v := Iff.rfl

theorem gauge.symm (h : gauge A B u v) : gauge B A v u := by
  obtain ⟨e,hp,hr,he,hi⟩ := h
  refine ⟨e.symm,fun q => ?_,fun q r => ?_,hi,he⟩
  · rw [← hp,e.apply_symm_apply]
  · apply e.injective
    rw [e.apply_symm_apply,hr,e.apply_symm_apply]

theorem tensor.trans {e : P ≃ₜ Q} {g : Q ≃ₜ R}
    (he : tensor A B u v e) (hg : tensor B C v w g) :
    tensor A C u w (e.trans g) := by
  intro i k x hx hk
  obtain ⟨j,hj⟩ := B.cover (e ((A.c i).symm x))
  let a := fun y => B.c j (e ((A.c i).symm y))
  let b := fun y => C.c k (g ((B.c j).symm y))
  let c := fun y => C.c k (g (e ((A.c i).symm y)))
  obtain ⟨da,ha⟩ := he i j x hx hj
  have hf : g ((B.c j).symm (a x)) ∈ (C.c k).source := by
    dsimp only [a]
    rw [(B.c j).left_inv hj]
    exact hk
  obtain ⟨db,hb⟩ := hg j k (a x) ((B.c j).map_source hj) hf
  have h : c =ᶠ[𝓝 x] b ∘ a := by
    have ht := e.continuous.continuousAt.comp ((A.c i).continuousAt_symm hx)
    filter_upwards [ht.eventually ((B.c j).open_source.eventually_mem hj)] with y hy
    dsimp only [Function.comp_apply,b,a,c]
    change e ((A.c i).symm y) ∈ (B.c j).source at hy
    rw [(B.c j).left_inv hy]
  refine ⟨(db.comp x da).congr_of_eventuallyEq h,fun z => ?_⟩
  change fderiv ℝ c x (u.J i x z) = w.J k (c x) (fderiv ℝ c x z) ∧
    u.Φ i x z = w.Φ k (c x) (fderiv ℝ c x z)
  have hz : fderiv ℝ a x (u.J i x z) = v.J j (a x) (fderiv ℝ a x z) ∧
      u.Φ i x z = v.Φ j (a x) (fderiv ℝ a x z) := ha z
  rw [h.fderiv_eq,h.self_of_nhds,fderiv_comp x (db.differentiableAt (by simp))
    (da.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hz.1,hz.2]
  exact hb _

theorem gauge.trans (h : gauge A B u v) (h' : gauge B C v w) : gauge A C u w := by
  obtain ⟨e,hp,hr,he,hi⟩ := h
  obtain ⟨d,hp',hr',he',hi'⟩ := h'
  exact ⟨e.trans d,fun p => (hp' (e p)).trans (hp p),fun p r =>
    (congrArg d (hr p r)).trans (hr' (e p) r),he.trans he',hi'.trans hi⟩

end Isom

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
