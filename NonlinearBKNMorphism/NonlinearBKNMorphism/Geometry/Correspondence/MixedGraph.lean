import NonlinearBKNMorphism.Geometry.Correspondence.GraphMeasure

/-!
# Graph integration with symplectic connections

The auxiliary volume exists without any closedness assumption. Only the
horizontal divergence uses the exterior derivative of the ambient form,
and only on triples with at least two vertical arguments.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Coupling.Global Sections Bochner MeasureTheory SmoothMorphism Filter
open scoped Manifold ContDiff Topology

/-- A test on smooth parametrizations. The last two vectors are
required to map to vertical vectors. -/
def MixedClosed (C B : Type*) [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {E X S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) (Ω : Subfibrations.TwoForm E X) : Prop :=
  ∀ (p : C → X) (U : Set C), IsOpen U →
    ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ p U → ∀ t ∈ U, ∀ u v w,
      D C B (f ∘ p) t v = 0 → D C B (f ∘ p) t w = 0 →
      extDeriv (plot Ω p) t ![u,v,w] = 0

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
    (hs : Subfibrations.SmoothTwo Ω)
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

include C hf hs nd hb base first second in
/-- Form the measure, finite subcover, subordinate partition and lifted
frame data on the total space. -/
theorem adapted_smooth :
    ∃ (μ : Measure X) (T : VolumeAtlas μ ν) (k : ℕ),
      Nonempty (Adapted T g f k (fun i => plot Ω (T.patch i).chart.symm) v w) := by
  let e := Module.finBasis ℝ V
  have reg (i : X) : ContinuousOn (C.jac Ω e i) (C.c i).source := by
    have h := (regularity_plot hs (C.c i).open_target (C.inverse i)).1.continuousOn
    have hm : ContinuousOn (C.matrix Ω e i) (C.c i).source := by
      simp_rw [funext (C.matrix_eq Ω e i)]
      exact (verticalMatrix (fun j => (fiberBasis B e j).val)).continuous.comp_continuousOn
        (h.comp (C.c i).continuousOn (fun _ ht => (C.c i).map_source ht))
    have hd : Continuous (Matrix.det : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ → ℝ) := continuous_id.matrix_det
    exact ((hb _).comp hf.continuous.continuousOn (C.maps i)).div
      (hd.comp_continuousOn hm).sqrt (fun x hx => (C.volume_pos hf Ω e nd i x hx).ne')

  obtain ⟨μ, J, hJ⟩ := DensityChart.exists_measure ν C.c (C.jac Ω e)
    (fun x => ⟨x, C.mem x⟩) (C.jac_pos hf Ω e nd) reg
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


namespace GraphVolume.Adapted

variable {E R X S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]
    [MeasurableSpace E] [MeasurableSpace R]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace R S]
    {μ : Measure X} {ν : Measure E} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure R} {A₀ : VolumeAtlas σ τ}
    {n k : ℕ} {g : Balanced A₀ n} {f : X → S}
    {Ω : Fin A.count → E → TwoForm E} {v w : S → Fin n → R}
    (J : Adapted A g f k Ω v w)
    (H : X → R → E)

def ofMixed (hs : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (Ω i) y)
    (hc : ∀ i y, y ∈ (A.patch i).chart.target → ∀ u j l,
      extDeriv (Ω i) y ![u,(J.e i j).val,(J.e i l).val] = 0)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,R) f) (hH : ∀ x r, D E R f x (H x r) = r)
    (ho : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r j,
      Ω i ((A.patch i).chart x)
        ![D E E (A.patch i).chart x (H x r), (J.e i j).val] = 0) :
    LiftedAtlas A g f k (fun x r => H x (v (f x) r)) (fun x r => H x (w (f x) r)) where
  idx := J.idx
  π := J.π
  h i y := lift (J.π i) (J.e i) (Ω i y)
  e := J.e
  ρ := J.density
  Ω := Ω
  maps := J.maps
  projects := J.projects
  jac i x hx := by
    rw [J.ratio i x hx, mul_div_cancel₀ _ ((A.patch i).positive x hx).ne']
  split i y hy b := ((lift_iff _ _ _ (J.system_invertible hf H hH i y hy) b _).mp rfl).1
  lift_smooth i y hy := lift_regular _ _ (J.system_invertible hf H hH i y hy) (hs i y hy)
  density_smooth i y hy := density_regular _ _ (hs i y hy) (J.det_pos i y hy).ne'
  form_diff i y hy := (hs i y hy).differentiableAt one_ne_zero
  positive i y hy := Real.sqrt_pos.mpr (J.det_pos i y hy)
  volume i y hy := Real.sq_sqrt (J.det_pos i y hy).le
  mixed i y hy b j l := hc i y hy _ j l
  orthogonal i y hy b := ((lift_iff _ _ _ (J.system_invertible hf H hH i y hy) b _).mp rfl).2
  first i x hx r := by
    rw [← J.first i x hx r]
    exact (J.lift_eq hf H hH ho i x hx _).symm
  second i x hx r := by
    rw [← J.second i x hx r]
    exact (J.lift_eq hf H hH ho i x hx _).symm

end GraphVolume.Adapted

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

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MeasurableSpace (B × V)] [BorelSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S]
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a : ℕ} {g : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (fc : FrameCharts g b)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A₀.patch i).chart (A₀.patch i).chart.source)
    (ν : Measure (B × V)) [ν.IsAddHaarMeasure]

include smooth₁ smooth₂ in
omit [BorelSpace X] [MeasurableSpace X] [CompactSpace X] [MeasurableSpace (B × V)]
    [BorelSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S] [FiniteDimensional ℝ B]
    [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem graph_smooth : Subfibrations.SmoothTwo (F.graphExtension Ω₁ Ω₂) := by
  have hs : Subfibrations.SmoothTwo (Subfibrations.pullTwo (B × V) F.map Ω₂) :=
    Subfibrations.SmoothTwo.pull F.smooth smooth₂
  intro n
  simpa only [SmoothMorphism.graphExtension, one_smul] using smooth₁.addScaled hs 1 (n := n)

include smooth₁ smooth₂ in
omit [BorelSpace X] [MeasurableSpace X] [CompactSpace X] [MeasurableSpace (B × V)]
    [BorelSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem graph_mixed (m₁ : MixedClosed (B × V) B P.f Ω₁) (m₂ : MixedClosed (B × V) B Q.f Ω₂) :
    MixedClosed (B × V) B P.f (F.graphExtension Ω₁ Ω₂) := by
  intro p U hU hp t ht u v w hv hw
  have hq := F.smooth.comp_contMDiffOn hp
  have eq : plot (F.graphExtension Ω₁ Ω₂) p =ᶠ[𝓝 t] plot Ω₁ p + plot Ω₂ (F.map ∘ p) := by
    filter_upwards [hU.mem_nhds ht] with y hy
    have d := (hp.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    unfold plot D
    rw [Pi.add_apply, mfderiv_comp y (F.smooth.mdifferentiable (by decide) _) d]
    rfl
  have hd₁ := ((regularity_plot smooth₁ hU hp).1.contDiffAt
    (hU.mem_nhds ht)).differentiableAt (by simp)
  have hd₂ := ((regularity_plot smooth₂ hU hq).1.contDiffAt
    (hU.mem_nhds ht)).differentiableAt (by simp)
  have he : Q.f ∘ F.map ∘ p = P.f ∘ p := funext fun y => F.over_apply (p y)
  rw [eq.extDeriv_eq, extDeriv_add hd₁ hd₂, ContinuousAlternatingMap.add_apply,
    m₁ p U hU hp t ht u v w hv hw, m₂ (F.map ∘ p) U hU hq t ht u v w
      (by rw [he]; exact hv) (by rw [he]; exact hw), add_zero]

include hf ind₁ ind₂ smooth₁ smooth₂ fc reg in
theorem graph_cover_smooth_of_change
    (base : ∀ i j s, s ∈ (A₀.patch i).chart.source → s ∈ (A₀.patch j).chart.source →
      (A₀.patch j).jac s = (A₀.patch i).jac s *
        |(fderiv ℝ ((A₀.patch j).chart ∘ (A₀.patch i).chart.symm) ((A₀.patch i).chart s)).det|) :
    GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν := by
  obtain ⟨idx,c,mem,fr,inv,maps,proj⟩ :=
    bundle_atlas P (fun i => (A₀.patch i).chart) A₀.covers reg fc.smooth
  let C : GraphVolume.Projecting V A₀ P.f := ⟨idx,c,mem,fr,inv,maps,proj⟩
  have h : Subfibrations.SmoothTwo (F.graphExtension Ω₁ Ω₂) := graph_smooth F smooth₁ smooth₂
  exact C.adapted_smooth (P.smooth.mdifferentiable (by decide)) _ h
    (graph_nondegenerate F hf ind₁ ind₂) fc.density base fc.first fc.second ν


include hf ind₁ ind₂ smooth₁ smooth₂ fc reg in
/-- Any fiberwise holomorphic morphism admits the adapted graph atlas.
The base volume measure and the two smooth forms determine the local
Jacobians needed for the horizontal Stokes argument. -/
theorem graph_cover_smooth [BorelSpace B] [τ.IsAddHaarMeasure] :
    GraphCover (Ω₁ := Ω₁) (Ω₂ := Ω₂) F b g ν := by
  refine graph_cover_smooth_of_change F hf ind₁ ind₂ b smooth₁ smooth₂ fc reg ν
    (A₀.jac_change fc.density ?_)
  intro i j
  apply contMDiffOn_iff_contDiffOn.mp
  refine ((reg j).of_le (by simp)).comp ((fc.smooth i).of_le (by simp) |>.mono ?_) ?_
  · exact fun _ ht => ht.1
  · exact fun _ ht => ht.2

end Hamiltonian
end NonlinearBKNMorphism.Graphs
