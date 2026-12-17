import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameRefinement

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

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000

namespace FramedAtlas
open BundleTypes
open ComplexSemisimple
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

def sectionAt (i : κ) (x : S) := U.σ i (j.e i x)

omit [Group G] [IsTopologicalGroup G] in
theorem projects (i : κ) (x : S) (hi : x ∈ (j.e i).source) :
    A.π (U.sectionAt i x) = x :=
  (U.frame i _ ((j.e i).map_source hi)).1.2.1.trans ((j.e i).left_inv hi)

omit [Group G] [IsTopologicalGroup G] in
theorem section_continuous (i : κ) (x : S) (hi : x ∈ (j.e i).source) :
    ContinuousAt (U.sectionAt i) x :=
  (U.frame i _ ((j.e i).map_source hi)).1.2.2.1.comp ((j.e i).continuousAt hi)

/-- The right multiplier taking the chosen section to the given point. -/
def ratio (i : κ) (p : P) : G :=
  ((patch pr (A.π p)).ρ (U.sectionAt i (A.π p)))⁻¹ * (patch pr (A.π p)).ρ p

omit [IsTopologicalGroup G] in
theorem ratio_eq {i : κ} {x : S} (hi : x ∈ (j.e i).source)
    {p : P} {g : G} (hp : p = A.R g (U.sectionAt i x)) :
    U.ratio pr i p = g := by
  have hπ : A.π p = x := ((A.fibers (U.sectionAt i x) p).mpr ⟨g,hp.symm⟩).symm.trans
    (U.projects i x hi)
  unfold ratio
  rw [hπ]
  exact frame_ratio pr (U.projects i x hi) hp

omit [IsTopologicalGroup G] in
theorem recover (i : κ) (p : P) (hi : A.π p ∈ (j.e i).source) :
    A.R (U.ratio pr i p) (U.sectionAt i (A.π p)) = p := by
  obtain ⟨g,hg⟩ := (A.fibers _ _).mp (U.projects i _ hi)
  rw [U.ratio_eq pr hi hg.symm]
  exact hg

omit [IsTopologicalGroup G] in
theorem ratio_local {i : κ} {p : P} (hi : A.π p ∈ (j.e i).source)
    {b : S} (hp : A.π p ∈ (patch pr b).V) :
    U.ratio pr i p =
      ((patch pr b).ρ (U.sectionAt i (A.π p)))⁻¹ * (patch pr b).ρ p := by
  let C := patch pr b
  let s := U.sectionAt i (A.π p)
  have hπ : A.π s = A.π p := U.projects i _ hi
  have hs := C.trivial s (hπ.symm ▸ hp)
  rw [hπ] at hs
  apply U.ratio_eq pr hi
  change p = A.R ((C.ρ s)⁻¹ * C.ρ p) s
  calc
    p = A.R (C.ρ p) (C.σ (A.π p)) := (C.trivial p hp).symm
    _ = A.R ((C.ρ s)⁻¹ * C.ρ p) (A.R (C.ρ s) (C.σ (A.π p))) := by
      rw [pr.act,mul_inv_cancel_left]
    _ = _ := by rw [hs]

theorem ratio_continuous (i : κ) (p : P) (hi : A.π p ∈ (j.e i).source) :
    ContinuousAt (U.ratio pr i) p := by
  let C := patch pr (A.π p)
  let s := U.sectionAt i ∘ A.π
  have hs : ContinuousAt s p := (U.section_continuous i _ hi).comp A.cπ.continuousAt
  have op : IsOpen (A.π ⁻¹' C.V) := C.op.preimage A.cπ
  have hsp : s p ∈ A.π ⁻¹' C.V := by
    change A.π (U.sectionAt i (A.π p)) ∈ C.V
    rw [U.projects _ _ hi]
    exact C.mem
  have h₁ := C.contGroup.continuousAt (op.mem_nhds hsp)
  have h₂ := C.contGroup.continuousAt (op.mem_nhds (show p ∈ A.π ⁻¹' C.V from C.mem))
  have h : ContinuousAt (fun q => (C.ρ (s q))⁻¹ * C.ρ q) p :=
    (h₁.comp hs).inv.mul h₂
  apply h.congr
  filter_upwards [A.cπ.continuousAt.eventually ((j.e i).open_source.mem_nhds hi),
    A.cπ.continuousAt.eventually (C.op.mem_nhds C.mem)] with q hq hq'
  exact (U.ratio_local pr hq hq').symm

omit [IsTopologicalGroup G] in
theorem ratio_hol (i k : κ) (x : S)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    GroupAt H (fun z => U.ratio pr i (U.sectionAt k ((j.e i).symm z))) (j.e i x) := by
  obtain ⟨g,hg,he⟩ := U.glue i k x hi hk
  have heq : (fun z => U.ratio pr i (U.sectionAt k ((j.e i).symm z))) =ᶠ[𝓝 (j.e i x)] g := by
    filter_upwards [he,(j.e i).open_target.mem_nhds ((j.e i).map_source hi)] with y hy hy'
    apply U.ratio_eq pr ((j.e i).map_target hy')
    unfold sectionAt
    rw [(j.e i).right_inv hy']
    exact hy
  refine ⟨hg.1.congr heq.symm,?_⟩
  intro l hl
  have hgl := hg.2 l (heq.self_of_nhds ▸ hl)
  apply hgl.congr_of_eventuallyEq
  filter_upwards [heq] with y hy
  exact congrArg (H.c l) hy

variable [FiniteDimensional ℂ Z] {n : ℕ}

def asPrincipal (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal (hc.groupFrame B) j P := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  refine ⟨A.π,fun p g => A.R g p,A.cπ,
    pr.joint.comp (continuous_snd.prodMk continuous_fst),pr.unit,
    fun p g h => pr.act g h p,fun p g => ((A.fibers _ _).mpr ⟨g,rfl⟩).symm,
    U.sectionAt,U.ratio pr,fun i x hi => (U.section_continuous i x hi).continuousWithinAt,
    fun i p hp => (U.ratio_continuous pr i p hp).continuousWithinAt,U.projects,
    fun i x hi => U.ratio_eq pr hi (pr.unit _).symm,U.recover pr,?_,?_⟩
  · intro i p g hp
    apply U.ratio_eq pr hp
    rw [← pr.act,U.recover pr _ _ hp]
  · intro i k x hi hk
    let a := U.ratio pr i (U.sectionAt k x)
    let m := fun w => a⁻¹ * U.ratio pr i (U.sectionAt k ((j.e i).symm w))
    have hg : GroupAt H m (j.e i x) := (GroupAt.const H a⁻¹ _).mul (U.ratio_hol pr i k x hi hk) hc
    have hm : m (j.e i x) ∈ (axisChart H e B).source := by
      unfold m
      rw [(j.e i).left_inv hi]
      change a⁻¹ * a ∈ _
      rw [inv_mul_cancel]
      exact hc.identityChart
    exact ⟨hg.1.eventually ((axisChart H e B).open_source.mem_nhds hm),
      axis_output B hg hm⟩

end FramedAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
