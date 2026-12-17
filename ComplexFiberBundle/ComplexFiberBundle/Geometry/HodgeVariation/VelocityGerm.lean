import ComplexFiberBundle.Geometry.HodgeVariation.NativeTwistPullback
import ComplexFiberBundle.Geometry.HodgeVariation.FiberwiseHolomorphicComparison

noncomputable section

open Filter
open scoped Topology Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
universe u

/-- Realize each vertical vector by a holomorphic curve germ in the
actual level set of a holomorphic submersion in coordinates. -/
theorem level_velocity {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {f : E → B} {a : E} (h : ContDiffAt ℂ 1 f a)
    (surj : Function.Surjective (fderiv ℂ f a)) (v : E) (hv : fderiv ℂ f a v = 0) :
    ∃ p : ℂ → E, p 0 = a ∧ HasDerivAt p v 0 ∧ ∀ᶠ t in 𝓝 0, f (p t) = f a := by
  let W := ↥(LinearMap.ker (fderiv ℂ f a).toLinearMap)
  have dim : Module.finrank ℂ W = Module.finrank ℂ E - Module.finrank ℂ B := by
    have hd := (fderiv ℂ f a).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top] at hd
    change Module.finrank ℂ (LinearMap.ker (fderiv ℂ f a).toLinearMap) = _
    omega
  obtain ⟨c,ha,hf,hc,hi⟩ := Submersion.local_normal_form h surj dim
  let d := fderiv ℂ c a
  have hd : HasFDerivAt c d a := (hc a ha).hasFDerivAt
  have hd₁ : (d v).1 = 0 := by
    have eq : ((ContinuousLinearMap.fst ℂ B W).comp d) = fderiv ℂ f a :=
      (((ContinuousLinearMap.fst ℂ B W).hasFDerivAt.comp a hd).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (hf z).symm)).unique
        (h.differentiableAt one_ne_zero).hasFDerivAt
    exact (congrArg (fun L : E →L[ℂ] B => L v) eq).trans hv
  have dI := (hi (c a) (c.map_source ha)).hasFDerivAt
  have hid := (dI.comp a hd).unique
    ((ContinuousLinearMap.id ℂ E).hasFDerivAt.congr_of_eventuallyEq
      (show c.symm ∘ c =ᶠ[𝓝 a] (ContinuousLinearMap.id ℂ E) from
        (c.open_source.eventually_mem ha).mono fun z hz => c.left_inv hz))
  let g : ℂ → B × W := fun t => c a + t • d v
  have dg : HasDerivAt g (d v) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const (d v)).const_add (c a))
  have hg : g 0 = c a := by simp [g]
  refine ⟨c.symm ∘ g, by rw [Function.comp_apply,hg,c.left_inv ha],?_,?_⟩
  · have dl : (fderiv ℂ c.symm (c a)) (d v) = v :=
      congrArg (fun L : E →L[ℂ] E => L v) hid
    have dI' : HasFDerivAt c.symm (fderiv ℂ c.symm (c a)) (g 0) := hg.symm ▸ dI
    exact dl ▸ dI'.comp_hasDerivAt (0 : ℂ) dg
  · filter_upwards [dg.continuousAt.eventually_mem
      (c.open_target.mem_nhds (hg.symm ▸ c.map_source ha))] with t ht
    rw [Function.comp_apply,← hf,c.right_inv ht]
    simp [g,hf,hd₁]

variable {A B C : ComplexManifold.{u}}

def holDerivative (F : ComplexManifold.HolomorphicMap A B) (a : A.carrier) :
    A.model →L[ℂ] B.model := mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) F a

lemma holDerivative_chart (F : ComplexManifold.HolomorphicMap A B) (a : A.carrier) :
    HasFDerivAt (chartAt B.model (F a) ∘ F ∘ (chartAt A.model a).symm)
      (holDerivative F a) (chartAt A.model a a) := by
  simpa [writtenInExtChartAt, mfld_simps, holDerivative] using! (F.holomorphic a).hasMFDerivAt.2

/-- Velocity germ in the canonical chart at the given point. -/
structure AtVelocity (A : ComplexManifold.{u}) (a : A.carrier)
    (p : ℂ → A.carrier) (v : A.model) : Prop where
  tendsto : Tendsto p (𝓝 0) (𝓝 a)
  initial : p 0 = a
  deriv : HasDerivAt (chartAt A.model a ∘ p) v 0

theorem AtVelocity.map {a : A.carrier} {p : ℂ → A.carrier} {v : A.model}
    (h : AtVelocity A a p v) (F : ComplexManifold.HolomorphicMap A B) :
    AtVelocity B (F a) (F ∘ p) (holDerivative F a v) := by
  refine ⟨(F.holomorphic a).continuousAt.tendsto.comp h.tendsto,
    congrArg F h.initial,?_⟩
  let i := chartAt A.model a
  let j := chartAt B.model (F a)
  have hd : HasFDerivAt (j ∘ F ∘ i.symm) (holDerivative F a) ((i ∘ p) 0) := by
    rw [Function.comp_apply,h.initial]
    exact holDerivative_chart F a
  apply (hd.comp_hasDerivAt 0 h.deriv).congr_of_eventuallyEq
  filter_upwards [h.tendsto.eventually_mem (i.open_source.mem_nhds (mem_chart_source _ _))]
    with z hz
  change j (F (p z)) = j (F (i.symm (i (p z))))
  rw [i.left_inv hz]

theorem AtVelocity.vertical {a : A.carrier} {p : ℂ → A.carrier} {v : A.model}
    (h : AtVelocity A a p v) (F : ComplexManifold.HolomorphicMap A B)
    (hf : ∀ᶠ t in 𝓝 0, F (p t) = F a) : holDerivative F a v = 0 :=
  (h.map F).deriv.unique ((hasDerivAt_const (0 : ℂ) (chartAt B.model (F a) (F a))).congr_of_eventuallyEq
    (hf.mono fun _ he => congrArg (chartAt B.model (F a)) he))


/-- Holomorphic arcs in the actual submersion fiber test every vertical
tangent vector, even if the fiber has dimension zero. -/
theorem fiber_velocity (F : ComplexManifold.HolomorphicMap A B) (a : A.carrier)
    (surj : Function.Surjective (holDerivative F a)) (v : A.model)
    (hv : holDerivative F a v = 0) :
    ∃ p : ℂ → A.carrier, AtVelocity A a p v ∧ ∀ᶠ t in 𝓝 0, F (p t) = F a := by
  let i := chartAt A.model a
  let j := chartAt B.model (F a)
  let f := j ∘ F ∘ i.symm
  have ha : a ∈ i.source := mem_chart_source _ _
  have hb : F a ∈ j.source := mem_chart_source _ _
  have hc : ContDiffAt ℂ 1 f (i a) := by
    have h : ContMDiffAt 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) 1 F a :=
      (analytic_of_holomorphic A B F F.holomorphic a).of_le le_top
    apply contDiffWithinAt_univ.mp
    simpa [writtenInExtChartAt, mfld_simps] using (contMDiffAt_iff.mp h).2
  have hd : fderiv ℂ f (i a) = holDerivative F a := (holDerivative_chart F a).fderiv
  obtain ⟨g,hg,dg,fg⟩ := level_velocity hc (hd.symm ▸ surj) v (hd.symm ▸ hv)
  have tg : Tendsto g (𝓝 0) (𝓝 (i a)) := hg ▸ dg.continuousAt.tendsto
  have tp : Tendsto (i.symm ∘ g) (𝓝 0) (𝓝 a) := by
    simpa only [i.left_inv ha] using
      (i.symm.continuousAt (i.map_source ha)).tendsto.comp tg
  refine ⟨i.symm ∘ g,⟨tp,by rw [Function.comp_apply,hg,i.left_inv ha],?_⟩,?_⟩
  · exact dg.congr_of_eventuallyEq ((tg.eventually_mem
      (i.open_target.mem_nhds (i.map_source ha))).mono fun z hz => i.right_inv hz)
  · filter_upwards [fg,((F.holomorphic a).continuousAt.tendsto.comp tp).eventually_mem
      (j.open_source.mem_nhds hb)] with t he ht
    apply j.injOn ht hb
    exact he.trans (congrArg (fun w => j (F w)) (i.left_inv ha))

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end