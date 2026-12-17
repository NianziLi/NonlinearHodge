import ComplexFiberBundle.Geometry.Mabuchi.OrbitTangentCharts

noncomputable section
open Set Filter Topology ChartedSpace MeasureTheory
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart GeodesicTrace InducedOrbit IntegralTransport PotentialConnection
namespace ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open private realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier]
    {P : LieChart G.carrier G.model}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {Ω : Forms n Y} {W : HolAction P n Y} {R : P.RealForm (W.stabilizer Ω)}
    {S : ComplexManifold.{0}} {D : Type} [TopologicalSpace D] {π : D → S.carrier}
    {ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ}

/-- The harmonic map from Definition 5.15, composed with the geodesic
orbit, solves the ambient equation for normalized potentials. The
quotient metric of Definition 5.15 need only be invariant. -/
theorem quotient_to_mabuchi
    (hG : IsComplexReductive G.model G.carrier)
    (hk : CompactRealFormVelocity G (W.stabilizer Ω))
    (ho : Kahler Ω)
    (hr : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier)
    (hc : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0)
    (hgeo : GeodesicAndHarmonic W Ω R)
    {h : D → G.carrier ⧸ W.stabilizer Ω}
    (hh : harmonicOnQuotient S G π ωS (W.stabilizer Ω) h) :
    MabuchiInSheets S π ωS (formOrbit W Ω ∘ h) := by
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := realLie G
  let K := W.stabilizer Ω
  obtain ⟨X,cs,lg,hi,hsplit⟩ := compactForm_of_velocity G K hG hk
  let := cs
  let := lg
  obtain ⟨l,charts,m,⟨_,_,hmfd,hπ,hσ,hsym,hpos,hsm,hact,_⟩,hf⟩ := hh
  let V := Fin l → ℝ
  let : ChartedSpace V (G.carrier ⧸ K) := charts
  let : IsManifold 𝓘(ℝ,V) ∞ (G.carrier ⧸ K) := hmfd
  have hs : SmoothQuotientSections G.model K V := by
    intro q
    obtain ⟨s,hd⟩ := hσ q
    exact ⟨s,hd.self_of_nhds.2,hd.mono fun _ h => h.1⟩
  have hm : IsSmoothRiemannianMetric V m := by
    refine ⟨hsym,hpos,?_⟩
    intro q c v w
    exact hsm q _ (c.map_source (mem_chart_source V q)) v w
  have hinv (b : G.carrier) (q : G.carrier ⧸ K) (v w : V) :
      m (b • q)
        (chartDifferential V V (fun p : G.carrier ⧸ K => b • p) q v)
        (chartDifferential V V (fun p : G.carrier ⧸ K => b • p) q w) = m q v w := by
    obtain ⟨F,he,hF⟩ := hact b
    have e : F = (fun p : G.carrier ⧸ K => b • p) := by
      funext p
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective p
      exact he g
    rw [e] at hF
    exact hF.2.2 q v w
  apply transfer_sheets hm _ _ hf
  · intro q c z _ a b
    exact test_in_chart hr hs (coefficient_test (A := W) ho c z a b) q
  · intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨_,_,_,_,⟨L⟩,I,_,_,hray,_⟩ := hgeo
    obtain ⟨T,hT⟩ := compact_directions hr hc hi
    let A := LinearEquiv.ofBijective (quotientFrame X G.model K V g).toLinearMap
      (quotientFrame_bijective X G.model K V hi hsplit hπ hs g)
    let B := (P.axisMap K).comp (T.comp A.symm.toLinearMap)
    let q : G.carrier ⧸ K := QuotientGroup.mk g
    refine ⟨(I.D q).comp ((dProject R g).comp B),?_⟩
    intro v
    let x := A.symm v
    let ξ := T x
    let Z := P.axisMap K ξ
    let f := fun t : ℝ => L.exp (t • Z)
    let c := cartanPath K L g Z
    have df : P.Curve f Z := L.tangent Z
    have ht : Tendsto f (𝓝 0) (𝓝 1) := df.start ▸ df.cont.tendsto
    have hjet := cartan_jet hπ hs hm hinv hi hsplit g x f df.start (L.add_time Z) ht (hT L x)
    have hv : quotientFrame X G.model K V g x = v := A.apply_symm_apply v
    dsimp only at hjet
    rw [hv] at hjet
    obtain ⟨he,hv',_,hu⟩ := hray L g ξ
    refine ⟨c,hjet,?_,hu⟩
    have hd := I.differential hv'
    have hn := I.normalized q (dProject R g Z)
    rw [he] at hd
    refine ⟨hn.1,?_,hd⟩
    change (∫ y, I.D q (dProject R g Z) y ∂volumeOf (formOrbit W Ω (c 0))) = 0
    have h₀ : c 0 = q := he
    rw [h₀]
    exact hn.2

end ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit
end
