import ComplexFiberBundle.Geometry.KahlerFibrations.CompactVelocityCharts
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameGroups

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
local notation "Z" => Coord n


open ComplexFiberBundle.Geometry.Mabuchi
variable [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [T2Space Y] [SecondCountableTopology Y]

variable [CompactSpace Y]

/-- A sequence of distinct-from-identity automorphisms approaching the
identity has a common normalized holomorphic velocity. Linear observations
that vanish along the sequence still vanish on that nonzero field. -/
theorem extractPolarizedVelocity (g : ℕ → Bihol n Y)
    (ht : ∀ y : Y, Tendsto (fun p : ℕ × Y => (g p.1).e p.2)
      (atTop ×ˢ 𝓝 y) (𝓝 y))
    (hne : ∀ m, g m ≠ 1) {d : ℕ} (x : Fin d → Y) (L : Fin d → Z →L[ℂ] ℂ)
    (hz : ∀ m i, L i (chartAt Z (x i) ((g m).e (x i)) - origin Z (x i)) = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℕ → ℝ, (∀ m, 0 < r m) ∧ Tendsto r atTop (𝓝 0) ∧
      ∃ W : holFields Z Y, W ≠ 0 ∧ CompactVelocity (g ∘ φ) r W ∧ ∀ i, L i (W.val (x i)) = 0 := by
  let M : ComplexManifold.{0} := { carrier := Y, model := Z }
  let a := fun m => ((g m).e : Y → Y)
  have hc : ConvergesMoving a id := by
    intro j hj y v hy
    exact (ht v).comp (hj.prodMk hy)
  have hn (m : ℕ) : a m ≠ id := fun h => hne m (bihol_ext (congrFun h))
  obtain ⟨φ,hφ,r,hr,h0,hnz,hv⟩ := existsNonzeroChartVelocity (E := Z) a
    (fun p q _ hp hq => chartAnalytic (standardChart M p) (standardChart M q)
      mdifferentiable_id hp hq)
    (fun m => (g m).e.continuous) hn
    (fun p m _ hp hq => chartAnalytic (standardChart M p) (standardChart M p)
      (g m).hol hp hq)
    (fun p _ hK hs => (mapAndValue hc (chartAt Z p) hK hs).1)
    (fun p _ hK hs => (mapAndValue hc (chartAt Z p) hK hs).2)
  let X := fun v => chartVelocity (a ∘ φ) r (chartAt Z v) v
  have hlim (y : Y) (K : Set Y) (hK : IsCompact K) (hs : K ⊆ (chartAt Z y).source) :
      (∀ᶠ m in atTop, MapsTo ((g ∘ φ) m).e K (chartAt Z y).source) ∧
      TendstoUniformlyOn (fun m v => (r m : ℂ)⁻¹ •
        (chartAt Z y (((g ∘ φ) m).e v) - chartAt Z y v))
        (fun v => frame Z y v (X v)) atTop K := by
    obtain ⟨hL,htrans⟩ := hv (chartAt Z y) (fun p _ hp hq =>
      chartAnalytic (standardChart M p) (standardChart M y) mdifferentiable_id hp hq)
    obtain ⟨hm,hu⟩ := hL K hK hs
    refine ⟨hm,?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with m hm'
    intro v hv
    have h := hm' v hv
    rw [htrans v (hs hv)] at h
    exact h
  have hol : X ∈ holFields Z Y := by
    intro y
    have hd := CompactVelocity.coordinateLimit (g ∘ φ) r X y (hlim y)
    exact (analyticMulti (chartAt Z y).open_target hd _
      ((chartAt Z y).map_source (mem_chart_source Z y))).contDiffAt
  let W : holFields Z Y := ⟨X,hol⟩
  have hw : CompactVelocity (g ∘ φ) r W := hlim
  refine ⟨φ,hφ,r,hr,h0,W,?_,hw,fun i => hw.sample (x i) (L i) (fun m => hz (φ m) i)⟩
  obtain ⟨v,hv⟩ := hnz
  exact fun eq => hv (congrFun (congrArg Subtype.val eq) v)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
