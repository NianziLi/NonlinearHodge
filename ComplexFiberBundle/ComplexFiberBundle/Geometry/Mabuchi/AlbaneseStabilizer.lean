import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseAction
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "I₀" => Icc (0:ℝ) 1
open private pullCoefficient from ComplexFiberBundle.Geometry.Mabuchi.CompactOrbitStabilizer


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.OrbitLimits
open ComplexFiberBundle.Geometry.Mabuchi.OrbitCharts
open private analyticAtlas jointEvaluation continuousLimit holomorphicLimit from
  ComplexFiberBundle.Geometry.Mabuchi.CompactOrbitStabilizer

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- The stabilizer of a Kähler form. -/
def stabilizer (A : Action n Y (complexFrame G)) (u : Forms n Y) :
    Subgroup G.carrier where
  carrier := {g | pull (A.act g) u = u}
  one_mem' := by rw [Set.mem_ofPred,show A.act 1 = 1 from bihol_ext A.one,pull_one]
  mul_mem' := by
    intro a b ha hb
    change pull (A.act a) u = u at ha
    change pull (A.act b) u = u at hb
    rw [Set.mem_ofPred,show A.act (a*b) = A.act a * A.act b from bihol_ext (A.mul a b),
      pull_mul,ha,hb]
  inv_mem' := by
    intro a ha
    have he : A.act (1 : G.carrier) = 1 := bihol_ext A.one
    have h : A.act a * A.act a⁻¹ = 1 := by
      rw [←show A.act (a*a⁻¹) = A.act a * A.act a⁻¹ from bihol_ext (A.mul a a⁻¹),
        mul_inv_cancel,he]
    have h' := congrArg (fun g => pull g u) h
    change pull (A.act a) u = u at ha
    change pull (A.act a * A.act a⁻¹) u = pull 1 u at h'
    rw [pull_mul,ha,pull_one] at h'
    exact h'

/-- Compactness of the stabilizer in the Lie topology via the compact-open
limit of both maps and inverse maps. -/
theorem stabilizer_compact (A : Action n Y (complexFrame G)) {Ω : Forms n Y}
    (hΩ : Kahler Ω) : IsCompact (stabilizer A Ω : Set G.carrier) := by
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  let F := stabilizer A Ω
  apply isCompact_iff_compactSpace.mpr
  apply isCompact_univ_iff.mp
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro t _
  let l : Filter ↥F := t
  have : l.NeBot := Ultrafilter.neBot _
  let f : ↥F → Bihol n Y := fun i => A.act i.val
  let k : ↥F → Bihol n Y := fun i => reverseBihol (f i)
  let b (x : Y) := (t.map (fun i => (f i).e x)).lim
  let c (x : Y) := (t.map (fun i => (k i).e x)).lim
  have hb (x : Y) : Tendsto (fun i => (f i).e x) l (𝓝 (b x)) :=
    Ultrafilter.le_nhds_lim _
  have hc (x : Y) : Tendsto (fun i => (k i).e x) l (𝓝 (c x)) :=
    Ultrafilter.le_nhds_lim _
  have hback (i : ↥F) : pull (f i) Ω = Ω := i.property
  have hinv (i : ↥F) : pull (k i) Ω = Ω := by
    calc
      _ = pull (k i) (pull (f i) Ω) := congrArg (pull (k i)) (hback i).symm
      _ = Ω := pull_reverse (k i) Ω
  have hB := jointEvaluation hΩ f b hback hb
  have hC := jointEvaluation hΩ k c hinv hc
  have left (x : Y) : c (b x) = x := by
    have ht := (hC (b x)).comp (tendsto_id.prodMk (hb x))
    have hu : Tendsto (fun i : ↥F => (k i).e ((f i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.symm_apply_apply x).symm
    exact tendsto_nhds_unique ht hu
  have right (x : Y) : b (c x) = x := by
    have ht := (hB (c x)).comp (tendsto_id.prodMk (hc x))
    have hu : Tendsto (fun i : ↥F => (f i).e ((k i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.apply_symm_apply x).symm
    exact tendsto_nhds_unique ht hu
  let e : Y ≃ₜ Y :=
    { toEquiv := ⟨b,c,left,right⟩
      continuous_toFun := continuousLimit (fun i => (f i).e) b hB
      continuous_invFun := continuousLimit (fun i => (k i).e) c hC }
  let d : Bihol n Y := ⟨e,holomorphicLimit f b hB,holomorphicLimit k c hC⟩
  let g : ↥F → G.carrier := Subtype.val
  let acting : G.carrier → C(Y,Y) := fun v => underlyingMap (A.act v)
  have hd : Tendsto (acting ∘ g) l (𝓝 (underlyingMap d)) := by
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK U hU hKU
    exact tube hK (fun i y => (f i).e y ∈ U)
      (fun y hy => hB y (hU.mem_nhds (hKU hy)))
  have hm : underlyingMap d ∈ closure (Set.range acting) :=
    mem_closure_of_tendsto hd (Eventually.of_forall fun i => ⟨g i,rfl⟩)
  obtain ⟨u,hu⟩ := A.closed d hm
  have hg : Tendsto g l (𝓝 u) := by
    have he : acting u = underlyingMap d :=
      ContinuousMap.ext (fun y => congrArg (fun q : Y ≃ₜ Y => q y) hu)
    apply A.embedding.tendsto_nhds_iff.mpr
    change Tendsto (acting ∘ g) l (𝓝 (acting u))
    rw [he]
    exact hd
  have huF : u ∈ F := by
    change pull (A.act u) Ω = Ω
    funext a z
    by_cases hz : z ∈ a.dom
    · have hh := (pullCoefficient A.act A.cont hΩ a u z hz).tendsto.comp hg
      have hh' : Tendsto (fun i => pull (A.act (g i)) Ω a z) l (𝓝 (Ω a z)) := by
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun i => (congrFun (congrFun (hback i) a) z).symm
      exact tendsto_nhds_unique hh hh'
    · exact ((hΩ.1 (moved (A.act u) a)).2.1 z hz).trans ((hΩ.1 a).2.1 z hz).symm
  refine ⟨⟨u,huF⟩,Set.mem_univ _,?_⟩
  exact (Topology.IsInducing.tendsto_nhds_iff
    (show Topology.IsInducing (Subtype.val : ↥F → G.carrier) from ⟨rfl⟩)).mpr hg

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
