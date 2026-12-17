import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E R Z ι ν κ η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {S T P Q : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace P] [TopologicalSpace Q]
    {H : Charts G Z η} {e : η}

section Transport
variable {A : Atlas P E S G ι} {B : Atlas Q R S G ν}
    {u : FixedTensor ι E Z} {v : FixedTensor ν R Z}

omit [Group G] [TopologicalSpace G] in
/-- Transport a single holomorphic section by the differentiable total
space isomorphism. The Higgs coefficient is unchanged in this frame. -/
theorem inFrame_model {r : P ≃ₜ Q}
    (hp : ∀ p, B.π (r p) = A.π p) (ht : Isom.tensor A B u v r)
    {c : OpenPartialHomeomorph S ℂ} {σ : ℂ → P} {z : ℂ} {b : Z}
    (h : inFrame A c u σ z b) : inFrame B c v (r ∘ σ) z b := by
  obtain ⟨hz,hπ,hs,hf⟩ := h
  refine ⟨hz,(hp _).trans hπ,r.continuous.continuousAt.comp hs,?_⟩
  intro j hj
  obtain ⟨i,hi⟩ := A.cover (σ z)
  let s := (A.c i) ∘ σ
  let f := fun y => B.c j (r ((A.c i).symm y))
  let q := (B.c j) ∘ r ∘ σ
  have hi' : r ((A.c i).symm (s z)) ∈ (B.c j).source := by
    simp only [s,Function.comp_apply,(A.c i).left_inv hi]
    exact hj
  have hq : q =ᶠ[𝓝 z] f ∘ s := by
    filter_upwards [hs ((A.c i).open_source.mem_nhds hi)] with w hw
    change B.c j (r (σ w)) = B.c j (r ((A.c i).symm (A.c i (σ w))))
    rw [(A.c i).left_inv hw]
  obtain ⟨ds,es⟩ := hf i hi
  obtain ⟨df,ef⟩ := ht i j (s z) ((A.c i).map_source hi) hi'
  have ds' : DifferentiableAt ℝ s z := ds
  have df' : DifferentiableAt ℝ f (s z) := df.differentiableAt (by simp)
  refine ⟨(df'.comp z ds').congr_of_eventuallyEq hq,fun w => ?_⟩
  have ew : fderiv ℝ s z (Complex.I*w) = u.J i (s z) (fderiv ℝ s z w) ∧
      u.Φ i (s z) (fderiv ℝ s z w) = w • b := es w
  have eu : fderiv ℝ f (s z) (u.J i (s z) (fderiv ℝ s z w)) =
        v.J j (f (s z)) (fderiv ℝ f (s z) (fderiv ℝ s z w)) ∧
      u.Φ i (s z) (fderiv ℝ s z w) =
        v.Φ j (f (s z)) (fderiv ℝ f (s z) (fderiv ℝ s z w)) := ef _
  change fderiv ℝ q z (Complex.I*w) = v.J j (q z) (fderiv ℝ q z w) ∧
    v.Φ j (q z) (fderiv ℝ q z w) = w • b
  rw [hq.fderiv_eq,hq.self_of_nhds,fderiv_comp z df' ds',
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ew.1]
  exact ⟨eu.1,eu.2.symm.trans ew.2⟩

end Transport

variable {D : Parameter} {A : D.Pts → Atlas P E S G ι}
    {B : D.Pts → Atlas Q R S G ν} {c : D.Pts → κ → OpenPartialHomeomorph S ℂ}
    {u : D.Pts → FixedTensor ι E Z} {v : D.Pts → FixedTensor ν R Z}

omit [Group G] in
/-- The total space isomorphisms are chosen point by point. Their
parameter dependence does not enter the transition functions. -/
theorem familyIn_model (h : ∀ t, Isom.gauge (A t) (B t) (u t) (v t))
    {f : Frames D (fun _ => P) κ Z} (hf : familyIn A c H u f) :
    ∃ g : Frames D (fun _ => Q) κ Z, g.domain = f.domain ∧ g.coeff = f.coeff ∧
      familyIn B c H v g := by
  choose r hp hr ht _ using h
  let g : Frames D (fun _ => Q) κ Z :=
    ⟨f.domain,fun i x t => r t ∘ f.lift i x t,f.coeff⟩
  refine ⟨g,rfl,rfl,hf.1,?_,?_⟩
  · intro i x w hw
    obtain ⟨hs,hc⟩ := hf.2.1 i x w hw
    exact ⟨inFrame_model (hp w.2) (ht w.2) hs,hc⟩
  · intro i x j y w hw hm hw'
    obtain ⟨l,hl,he⟩ := hf.2.2 i x j y w hw hm hw'
    refine ⟨l,hl,?_⟩
    filter_upwards [he] with p h₁
    exact (congrArg (r p.2) h₁).trans (hr p.2 _ _)

omit [Group G] in
theorem familyIn_model_iff (h : ∀ t, Isom.gauge (A t) (B t) (u t) (v t)) :
    (∃ f : Frames D (fun _ => P) κ Z, familyIn A c H u f) ↔
    (∃ g : Frames D (fun _ => Q) κ Z, familyIn B c H v g) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,_,_,hg⟩ := familyIn_model h hf
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,_,_,hf⟩ := familyIn_model (fun t => (h t).symm) hg
    exact ⟨f,hf⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
