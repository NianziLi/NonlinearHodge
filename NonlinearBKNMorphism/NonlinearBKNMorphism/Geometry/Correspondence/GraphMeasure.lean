import NonlinearBKNMorphism.Geometry.Correspondence.GraphDensity
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianGraph
import NonlinearBKNMorphism.Geometry.Correspondence.BundleCharts
import NonlinearBKNMorphism.Analysis.Integration.JacobianChange

/-!
# Horizontal volume from the base atlas and the two closed forms

The only chart Jacobians supplied are on the base. The measure on the
graph is obtained by gluing the local vertical densities, and the finite
atlas for integration by parts is built from its coordinate formulas.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Coupling.Global Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology

namespace GraphVolume.Projecting

variable {B V X S : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (B × V)] [BorelSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} {A : VolumeAtlas σ τ} {f : X → S}
    (C : Projecting V A f) (hf : MDifferentiable 𝓘(ℝ,B × V) 𝓘(ℝ,B) f)
    (Ω : Subfibrations.TwoForm (B × V) X)
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    (nd : ∀ x u, D (B × V) B f x u = 0 →
      (∀ w, D (B × V) B f x w = 0 → val Ω x ![u,w] = 0) → u = 0)
    (hb : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (base : ∀ i j s, s ∈ (A.patch i).chart.source → s ∈ (A.patch j).chart.source →
      (A.patch j).jac s = (A.patch i).jac s *
        |(fderiv ℝ ((A.patch j).chart ∘ (A.patch i).chart.symm) ((A.patch i).chart s)).det|)
    {n : ℕ} {g : Balanced A n} {v w : S → Fin n → B}
    (first : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
      D B B (A.patch i).chart.symm ((A.patch i).chart s) (g.v i s r) = v s r)
    (second : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
      D B B (A.patch i).chart.symm ((A.patch i).chart s) (g.w i s r) = w s r)
    (ν : Measure (B × V)) [ν.IsAddHaarMeasure]

include C hf hs hc nd hb base first second in
/-- Form the measure, finite subcover, subordinate partition and lifted
frame data on the total space. -/
theorem adapted :
    ∃ (μ : Measure X) (T : VolumeAtlas μ ν) (k : ℕ),
      Nonempty (Adapted T g f k (fun i => plot Ω (T.patch i).chart.symm) v w) := by
  let e := Module.finBasis ℝ V
  obtain ⟨μ, J, hJ⟩ := DensityChart.exists_measure ν C.c (C.jac Ω e)
    (fun x => ⟨x, C.mem x⟩) (C.jac_pos hf Ω e nd) (C.jac_regular hf Ω e nd hs hc hb)
    C.diff (C.jac_change hf Ω e nd base)
  let U : VolumeCover μ ν X := {
    patch := fun i => (J i).toDensityChart
    forward := fun i _ hx => (C.forward i).contMDiffAt ((C.c i).open_source.mem_nhds hx)
    inverse := fun i _ hx => (C.inverse i).contMDiffAt ((C.c i).open_target.mem_nhds hx)
    covers := fun x => ⟨x, C.mem x⟩ }
  refine ⟨μ, U.toVolumeAtlas, Module.finrank ℝ V, ⟨{
    idx := fun i => C.idx (U.index i)
    π := fun _ => ContinuousLinearMap.fst ℝ B V
    e := fun _ => fiberBasis B e
    smooth := fun i => C.inverse (U.index i)
    maps := fun i => C.maps (U.index i)
    projects := fun i => C.projects (U.index i)
    product_volume := ?_
    first := ?_
    second := ?_ }⟩⟩
  · intro i x hx
    let j := U.index i
    change ((A.patch (C.idx j)).jac (f x) /
      ((C.c j).source.indicator (J j).J x)) ^ 2 =
        (verticalMatrix (fun l => (fiberBasis B e l).val) (plot Ω (C.c j).symm (C.c j x))).det
    rw [Set.indicator_of_mem (show x ∈ (C.c j).source from hx), hJ,
      ← C.matrix_eq, jac, div_div_eq_mul_div, mul_div_cancel_left₀ _
        ((A.patch _).positive _ (C.maps j x hx)).ne', volume, Real.sq_sqrt
        (C.det_pos hf Ω e nd j x hx).le]
  · intro i x hx r
    have hy := C.maps (U.index i) x hx
    rw [← first _ _ hy]
    exact forward_chart A _ _ hy _
  · intro i x hx r
    have hy := C.maps (U.index i) x hx
    rw [← second _ _ hy]
    exact forward_chart A _ _ hy _

end GraphVolume.Projecting

namespace Hamiltonian

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

variable {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))

include hf ind₁ ind₂ in
/-- Nondegeneracy on the fibers only uses the fiberwise holomorphic
map and the restrictions of the two Kähler forms. -/
theorem graph_nondegenerate (x : X) (u : B × V) (hu : D (B × V) B P.f x u = 0)
    (hz : ∀ w, D (B × V) B P.f x w = 0 → val (F.graphExtension Ω₁ Ω₂) x ![u,w] = 0) :
    u = 0 := by
  let v : verticalSpace B V P.f x := ⟨u,hu⟩
  by_contra hn
  have hv : v ≠ 0 := fun he => hn (congrArg Subtype.val he)
  have h := (F.graphExtension_eval (Ω₁ := Ω₁) (Ω₂ := Ω₂) x v.val (P.J x v).val).symm.trans
    (hz (P.J x v).val (P.J x v).property)
  change bilinear (val Ω₁ x) v.val (P.J x v).val +
    bilinear (val Ω₂ (F.map x)) (F.dv x v).val (F.dv x (P.J x v)).val = 0 at h
  rw [hf] at h
  have eq := congrArg₂ (fun a b : ℝ => a + b)
    ((fiberHermitian_re P g₁ x v v).trans (ind₁.restricts x v (P.J x v)).symm)
    ((fiberHermitian_re Q g₂ (F.map x) (F.dv x v) (F.dv x v)).trans
      (ind₂.restricts _ (F.dv x v) (Q.J (F.map x) (F.dv x v))).symm)
  have h₂ : 0 ≤ ((fiberHermitian Q g₂ (F.map x)).form (F.dv x v) (F.dv x v)).re := by
    by_cases he : F.dv x v = 0
    · simp [he]
    · exact ((fiberHermitian Q g₂ _).pos _ he).le
  exact (add_pos_of_pos_of_nonneg ((fiberHermitian P g₁ x).pos v hv) h₂).ne' (eq.trans h)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MeasurableSpace (B × V)] [BorelSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S]
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a : ℕ} {g : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)
    (fc : FrameCharts g b)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)
    (ν : Measure (B × V)) [ν.IsAddHaarMeasure]

include hf ind₁ ind₂ smooth₁ smooth₂ closed₁ closed₂ fc reg in
theorem graph_cover_of_change
    (base : ∀ i j s, s ∈ (A₀.patch i).chart.source → s ∈ (A₀.patch j).chart.source →
      (A₀.patch j).jac s = (A₀.patch i).jac s *
        |(fderiv ℝ ((A₀.patch j).chart ∘ (A₀.patch i).chart.symm) ((A₀.patch i).chart s)).det|) :
    GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν := by
  obtain ⟨idx,c,mem,fr,inv,maps,proj⟩ :=
    bundle_atlas P (fun i => (A₀.patch i).chart) A₀.covers reg fc.smooth
  let C : GraphVolume.Projecting V A₀ P.f := ⟨idx,c,mem,fr,inv,maps,proj⟩
  have h := F.graphExtension_regular Ω₁ Ω₂ smooth₁ smooth₂ closed₁ closed₂
  exact C.adapted (P.smooth.mdifferentiable (by decide)) _ h.1 h.2
    (graph_nondegenerate F hf ind₁ ind₂) fc.density base fc.first fc.second ν


include hf ind₁ ind₂ smooth₁ smooth₂ closed₁ closed₂ fc reg in
/-- Any fiberwise holomorphic morphism admits the adapted graph atlas.
The base volume measure and the two closed forms determine the local
Jacobians needed for the horizontal Stokes argument. -/
theorem graph_cover [BorelSpace B] [τ.IsAddHaarMeasure] :
    GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν := by
  refine graph_cover_of_change F hf ind₁ ind₂ b smooth₁ smooth₂ closed₁ closed₂ fc reg ν
    (A₀.jac_change fc.density ?_)
  intro i j
  apply contMDiffOn_iff_contDiffOn.mp
  refine ((reg j).of_le (by simp)).comp ((fc.smooth i).of_le (by simp) |>.mono ?_) ?_
  · exact fun _ ht => ht.1
  · exact fun _ ht => ht.2

end Hamiltonian
end NonlinearBKNMorphism.Graphs
