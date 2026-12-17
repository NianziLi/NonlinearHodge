import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReading
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartan
import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultSemisimple
import ComplexFiberBundle.Geometry.HodgeVariation.PolarCosetLift

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S ι κ ν F : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ConnectedSpace G] {K : Subgroup G} {R : Set P}
    {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) ν}

variable (Λ : LieCharts G)

omit [T2Space G] [ConnectedSpace G] [IsTopologicalGroup G] in
theorem smooth_patch_ratio {a : S} (C : PrincipalPatch A D Λ.dolbeaultCharts a)
    {f : ℂ → P} {z : ℂ} {l : ι} (hf : ContinuousAt f z)
    (hl : f z ∈ (A.c l).source) (ha : A.π (f z) ∈ C.V)
    (hs : ContDiffAt ℝ ∞ (A.c l ∘ f) z)
    (Hreal : letI := Λ.charts; LieGroup 𝓘(ℝ,(Coord Λ.dim)) ∞ G) :
    letI := Λ.charts
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,(Coord Λ.dim)) ∞ (C.ρ ∘ f) z := by
  let := Λ.charts
  let : LieGroup 𝓘(ℝ,(Coord Λ.dim)) ∞ G := Hreal
  let m := C.ρ (f z)
  have hm : m ∈ (Λ.dolbeaultCharts.c m).source := Λ.mem m
  have hρ : ContinuousAt C.ρ (f z) :=
    C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds ha)
  have hd : ContDiffAt ℝ ∞ (Λ.dolbeaultCharts.c m ∘ (C.ρ ∘ f)) z := by
    have h := C.coSmooth l m _ ((A.c l).map_source hl)
      (by rwa [(A.c l).left_inv hl]) (by rwa [(A.c l).left_inv hl])
    apply (h.comp z hs).congr_of_eventuallyEq
    filter_upwards [hf.eventually ((A.c l).open_source.eventually_mem hl)] with y hy
    simp only [Function.comp_apply,(A.c l).left_inv hy]
  have hd' : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,(Coord Λ.dim)) ∞ (Λ.dolbeaultCharts.c m ∘ (C.ρ ∘ f)) z :=
    contMDiffAt_iff_contDiffAt.mpr hd
  have hinv : ContMDiffOn 𝓘(ℝ,(Coord Λ.dim)) 𝓘(ℝ,(Coord Λ.dim)) ∞ (Λ.dolbeaultCharts.c m).symm (Λ.dolbeaultCharts.c m).target :=
    contMDiffOn_chart_symm
  have hinv' := hinv.contMDiffAt ((Λ.dolbeaultCharts.c m).open_target.mem_nhds ((Λ.dolbeaultCharts.c m).map_source hm))
  apply (hinv'.comp z hd').congr_of_eventuallyEq
  filter_upwards [(hρ.comp hf).eventually ((Λ.dolbeaultCharts.c m).open_source.eventually_mem hm)] with y hy
  exact ((Λ.dolbeaultCharts.c m).left_inv hy).symm

variable {u : FixedTensor ι E (Coord Λ.dim)}
    (U : FramedAtlas A j Λ.dolbeaultCharts u) (pr : Principal A D Λ.dolbeaultCharts)
    (hg : ComplexSemisimple Λ.dolbeaultCharts 1) (hu : fixedPair A Λ.dolbeaultCharts 1 F u)

include pr hg hu in
theorem local_compact_ratio (ss : SemisimpleGroup G) (hR : Reduction A K R)
    (i : κ) {z : ℂ} (hz : z ∈ (j.e i).target) :
    letI := Λ.charts
    ∃ c : ℂ → G, ∀ᶠ w in 𝓝 z, A.R (c w) (U.σ i w) ∈ R ∧
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,(Coord Λ.dim)) ∞ c w := by
  let := Λ.charts
  have := Λ.analytic
  have := Λ.countable
  have : LieGroup 𝓘(ℝ,(Coord Λ.dim)) ∞ G := cartanRealLieGroup (Λ.reductive ss)
  let x := A.π (U.σ i z)
  obtain ⟨s,hs⟩ := hR x
  let C := BundleTypes.patch pr x
  let f := A.π ∘ U.σ i
  let t := s ∘ f
  have hf : ContinuousAt f z := A.cπ.continuousAt.comp (U.frame i z hz).1.2.2.1
  refine ⟨fun w => (C.ρ (U.σ i w))⁻¹ * C.ρ (t w),?_⟩
  filter_upwards [hf.eventually hs,hf.eventually (C.op.eventually_mem C.mem),
    (j.e i).open_target.eventually_mem hz] with w hh hV hw
  have hπ : A.π (t w) = f w := hh.1
  have hV' : A.π (t w) ∈ C.V := by rwa [hπ]
  constructor
  · have hr : t w ∈ R := (hh.2.2 _ hπ).mpr ⟨1,K.one_mem,pr.unit _⟩
    have he : A.R ((C.ρ (U.σ i w))⁻¹ * C.ρ (t w)) (U.σ i w) = t w := by
      have h₁ := C.trivial (U.σ i w) hV
      have h₂ := C.trivial (t w) hV'
      rw [hπ] at h₂
      refine (congrArg (A.R ((C.ρ (U.σ i w))⁻¹ * C.ρ (t w))) h₁.symm).trans ?_
      rw [pr.act,mul_inv_cancel_left]
      exact h₂
    rwa [he]
  obtain ⟨a,b,ha,hb,hab⟩ := hh.2.1.2 (U.σ i w) rfl
  have hc := (U.frame i w hw).1.2.2.1
  have hd := U.frame_smooth pr hg hu hw ha
  have ht : ContDiffAt ℝ ∞ (A.c b ∘ t) w := by
    apply (hab.comp w hd).congr_of_eventuallyEq
    filter_upwards [hc.eventually ((A.c a).open_source.eventually_mem ha)] with y hy
    simp only [Function.comp_apply,t,f,(A.c a).left_inv hy]
  have h₁ := smooth_patch_ratio Λ C hc ha hV hd inferInstance
  have h₂ := smooth_patch_ratio Λ C (f := t)
    (hh.2.1.1.comp (A.cπ.continuousAt.comp hc)) hb hV' ht inferInstance
  exact h₁.inv.mul h₂

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end


noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S ι κ ν F : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ConnectedSpace G] {K : Subgroup G} {R : Set P}
    {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) ν}

variable (Λ : LieCharts G)
    {u : FixedTensor ι E (Coord Λ.dim)}
    (U : FramedAtlas A j Λ.dolbeaultCharts u) (pr : Principal A D Λ.dolbeaultCharts)
    (hg : ComplexSemisimple Λ.dolbeaultCharts 1) (hu : fixedPair A Λ.dolbeaultCharts 1 F u)

include pr in
omit [ConnectedSpace G] [T2Space G] [IsTopologicalGroup G] in
theorem compact_ratio (hR : Reduction A K R) {p : P} {g h : G}
    (hg : A.R g p ∈ R) : A.R h p ∈ R ↔ g⁻¹ * h ∈ K := by
  let x := A.π p
  obtain ⟨s,hs⟩ := hR x
  obtain ⟨hπ,_,h₀⟩ := hs.self_of_nhds
  have hr (a : G) : A.π (A.R a p) = x := ((A.fibers _ _).mpr ⟨a,rfl⟩).symm
  obtain ⟨u,hu,hug⟩ := (h₀ _ (hr g)).mp hg
  constructor
  · intro hh
    obtain ⟨v,hv,hvh⟩ := (h₀ _ (hr h)).mp hh
    have he : u * (g⁻¹ * h) = v := by
      have h₁ : A.R (u * (g⁻¹ * h)) (s x) = A.R v (s x) := by
        rw [← pr.act,hug,pr.act,mul_inv_cancel_left,hvh]
      have ht := BundleTypes.frame_ratio pr hπ h₁.symm
      have ht' := BundleTypes.frame_ratio pr hπ (g := v) (q := A.R v (s x)) rfl
      exact ht.symm.trans ht'
    exact (K.mul_mem_cancel_left hu).mp (he.symm ▸ hv)
  · intro hh
    refine (h₀ _ (hr h)).mpr ⟨u * (g⁻¹ * h),K.mul_mem hu hh,?_⟩
    rw [← pr.act,hug,pr.act,mul_inv_cancel_left]

include pr hg hu in
/-- A compact reduction has smooth representatives on each entire
holomorphic frame chart. The representative chosen from a coset agrees
for all local trivializations of the reduction. -/
theorem compact_frame_of_maximal (ss : SemisimpleGroup G)
    (hK : IsMaximalCompact K) (hR : Reduction A K R) :
    ∃ c : κ → ℂ → G, ∀ i z, z ∈ (j.e i).target →
      A.R (c i z) (U.σ i z) ∈ R ∧ ContinuousAt (c i) z ∧
      ∀ m, c i z ∈ (Λ.dolbeaultCharts.c m).source →
        ContDiffAt ℝ ∞ (Λ.dolbeaultCharts.c m ∘ c i) z := by
  let := Λ.charts
  have := Λ.analytic
  have := Λ.countable
  have := Λ.regular
  have hG := Λ.reductive ss
  have : LieGroup 𝓘(ℝ,Coord Λ.dim) ∞ G := cartanRealLieGroup hG
  obtain ⟨p,hp,hr,he⟩ := polar_coset_lift hG K hK
  have hex (i : κ) (z : ℂ) : ∃ a, z ∈ (j.e i).target → A.R a (U.σ i z) ∈ R := by
    by_cases hz : z ∈ (j.e i).target
    · obtain ⟨f,hf⟩ := local_compact_ratio Λ U pr hg hu ss hR i hz
      exact ⟨f z,fun _ => hf.self_of_nhds.1⟩
    exact ⟨1,fun h => False.elim (hz h)⟩
  choose a ha using hex
  refine ⟨fun i => p ∘ a i,?_⟩
  intro i z hz
  obtain ⟨f,hf⟩ := local_compact_ratio Λ U pr hg hu ss hR i hz
  have hc : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Coord Λ.dim) ∞ (p ∘ a i) z := by
    apply ((hp _).comp z hf.self_of_nhds.2).congr_of_eventuallyEq
    filter_upwards [hf,(j.e i).open_target.eventually_mem hz] with w hw hw'
    exact he _ _ ((compact_ratio Λ pr hR (ha i w hw')).mp hw.1)
  refine ⟨(compact_ratio Λ pr hR (ha i z hz)).mpr (hr _),hc.continuousAt,?_⟩
  intro m hm
  have hchart : ContMDiffOn 𝓘(ℝ,Coord Λ.dim) 𝓘(ℝ,Coord Λ.dim)
      ∞ (Λ.dolbeaultCharts.c m) (Λ.dolbeaultCharts.c m).source := contMDiffOn_chart
  exact contMDiffAt_iff_contDiffAt.mp
    ((hchart.contMDiffAt ((Λ.dolbeaultCharts.c m).open_source.mem_nhds hm)).comp z hc)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end