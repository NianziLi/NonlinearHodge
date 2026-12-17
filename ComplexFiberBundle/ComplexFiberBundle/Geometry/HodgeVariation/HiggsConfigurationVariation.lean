import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFieldDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : Y → Subtype (stablePair A j.e H e F)}
    {w : Y → Fiber F A j.e H e} {t : Y}

variable [T2Space S] [CompactSpace S] [ConnectedSpace S]

theorem configuration_quadratic (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
    (hd : fieldDiff A (fun y => (r y).val) t) :
    ∃ d : Y → quadratic j, ∀ L : (quadratic j) →ₗ[ℂ] ℂ,
      let K := fun y => L (fiberQuadratic (j := j) pr hc (w y))
      DifferentiableAt ℝ K t ∧ ∀ h, fderiv ℝ K t h = L (d h) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  obtain ⟨k,hk⟩ := j.cover p
  let x := j.e k p
  obtain ⟨δ,hδ,hD⟩ := Metric.isOpen_iff.mp (j.e k).open_target x ((j.e k).map_source hk)
  obtain ⟨s,R,hR⟩ := QuadraticControl.reconstruct_in_disc j k x δ hδ hD
  let V (y : Y) (l : s) := (fiberQuadratic (j := j) pr hc (w y)).val k l.val.val
  have hV : DifferentiableAt ℝ V t := by
    apply differentiableAt_pi.mpr
    intro l
    obtain ⟨σ,a,hs⟩ := actual_frame (j := j) pr hc (w t) (r t) (hr t) (hD l.val.property)
    obtain ⟨i,hi⟩ := A.cover (σ l.val.val)
    exact (sample_real_derivative (j := j) (r := r) (w := w) pr hc hr hd hs hi).1
  refine ⟨fun h => R (fderiv ℝ V t h),?_⟩
  intro L
  let B := (L.comp R).toContinuousLinearMap.restrictScalars ℝ
  have he : (fun y => L (fiberQuadratic (j := j) pr hc (w y))) = B ∘ V := by
    funext y
    change _ = L (R (fun l : s => (fiberQuadratic (j := j) pr hc (w y)).val k l.val.val))
    rw [hR]
  have hm := B.hasFDerivAt.comp t hV.hasFDerivAt
  dsimp only
  rw [he]
  exact ⟨hm.differentiableAt,fun h => DFunLike.congr_fun hm.fderiv h⟩

/-- The mixed quadratic term read in any fixed central frame. -/
def FieldMixed (j : CurveAtlas S κ) (hc : ComplexSemisimple H e)
    (r : Y → Subtype (stablePair A j.e H e F)) (t h : Y)
    (q : quadratic j) : Prop :=
  ∀ (k : κ) (z : ℂ) (σ : ℂ → P) (a : Z), FrameGerm A (j.e k) (r t).val σ z a →
    ∀ i, σ z ∈ (A.c i).source →
      q.val k z = hc.chartKilling a (fieldSpeed A (fun y => (r y).val) t h σ i z)

omit [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S] [ConnectedSpace S] in
theorem fieldMixed_unique (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
    {h : Y} {p q : quadratic j}
    (hp : FieldMixed j hc r t h p) (hq : FieldMixed j hc r t h q) : p = q := by
  apply Subtype.ext
  funext k z
  by_cases hz : z ∈ (j.e k).target
  · obtain ⟨σ,a,hs⟩ := actual_frame (j := j) pr hc (w t) (r t) (hr t) hz
    obtain ⟨i,hi⟩ := A.cover (σ z)
    exact (hp k z σ a hs i hi).trans (hq k z σ a hs i hi).symm
  rw [p.property.1 k z hz,q.property.1 k z hz]

theorem configuration_hamiltonian (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
    (hd : fieldDiff A (fun y => (r y).val) t) :
    (∀ ξ : RealTangent j, DifferentiableAt ℝ (fun y => fiberHamiltonian pr hc ξ (w y)) t) ∧
    ∀ h : Y, ∃! q : quadratic j, FieldMixed j hc r t h q ∧
      ∀ ξ : RealTangent j, fderiv ℝ (fun y => fiberHamiltonian pr hc ξ (w y)) t h =
        (1/2 : ℂ) * functional ξ q := by
  obtain ⟨d,hD⟩ := configuration_quadratic (j := j) (r := r) (w := w) pr hc hr hd
  refine ⟨fun ξ => (hD (quarterIntegral ξ)).1,?_⟩
  intro h
  let q := (1/2 : ℂ) • d h
  have hm : FieldMixed j hc r t h q := by
    intro k z σ a hs i hi
    have he := ((hD (coefficientMap j k z)).2 h).symm.trans
      ((sample_real_derivative (j := j) (r := r) (w := w) pr hc hr hd hs hi).2 h)
    change (1/2 : ℂ) * coefficientMap j k z (d h) = _
    rw [he]
    ring
  refine ⟨q,⟨hm,?_⟩,fun q' hq' =>
    fieldMixed_unique (j := j) (w := w) pr hc hr hq'.1 hm⟩
  intro ξ
  refine ((hD (quarterIntegral ξ)).2 h).trans ?_
  change (1/4 : ℂ) * functional ξ (d h) = (1/2 : ℂ) * functional ξ ((1/2 : ℂ) • d h)
  rw [map_smul,smul_eq_mul]
  ring

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
