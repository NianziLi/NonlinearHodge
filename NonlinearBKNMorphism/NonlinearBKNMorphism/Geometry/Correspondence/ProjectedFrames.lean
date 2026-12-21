import NonlinearBKNMorphism.Geometry.Correspondence.BalancedCoherent
import NonlinearBKNMorphism.Geometry.Correspondence.GraphVolume

/-!
# Projecting a spanning frame from the source of a submersion

Use the given chart derivatives to transport multiplication by i to
the base coordinates. The projection of a generating family still
spans, including where some of its projected directions vanish.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling Graphs.Hamiltonian MeasureTheory
open scoped Manifold ContDiff

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}



namespace FiberBlocks

open Graphs Coupling.Global Filter
open scoped Topology

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    (P : FiberBlocks g A C π)
    (U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,B × V) x)

/-- Coordinate compatibility of the trivializations and the frame.
The last equality is complex linearity of the projection on each pair. -/
structure Framed : Prop where
  projects : ∀ i a x, x ∈ (T.patch (P.patch i a)).chart.source →
    ((T.patch (P.patch i a)).chart x).1 = (A.patch i).chart (π x)
  first : ∀ i x, x ∈ (T.patch i).chart.source → ∀ j, g.v i x j =
    T.coordVector (fun z => U z j) i x
  second : ∀ i x, x ∈ (T.patch i).chart.source → ∀ j, g.w i x j =
    T.coordVector (fun z => W z j) i x
  spans : ∀ x, Submodule.span ℝ (Set.range (U x) ∪ Set.range (W x)) = ⊤
  complex : ∀ x j, D (B × V) B π x (W x j) = Complex.I • D (B × V) B π x (U x j)

variable {P U W} (f : P.Framed U W)
    (hp : MDifferentiable 𝓘(ℝ,B × V) 𝓘(ℝ,B) π)

omit [IsScalarTower ℝ ℂ B] in
include f hp in
theorem Framed.projection (i : Fin A.count) (a : Fin C.count) (x : X)
    (hx : x ∈ (T.patch (P.patch i a)).chart.source) (hi : π x ∈ (A.patch i).chart.source)
    (u : B × V) :
    (D (B × V) (B × V) (T.patch (P.patch i a)).chart x u).1 =
      D B B (A.patch i).chart (π x) (D (B × V) B π x u) := by
  let l := ContinuousLinearMap.fst ℝ B V
  have eq : l ∘ (T.patch (P.patch i a)).chart =ᶠ[𝓝 x] (A.patch i).chart ∘ π :=
    ((T.patch (P.patch i a)).chart.open_source.eventually_mem hx).mono (f.projects i a)
  have he := eq.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp _ l.differentiableAt.mdifferentiableAt (T.chart_diff _ _ hx),
    mfderiv_eq_fderiv, l.fderiv, mfderiv_comp _ (A.chart_diff _ _ hi) (hp x)] at he
  exact DFunLike.congr_fun he u

omit [IsScalarTower ℝ ℂ B] in
include f in
theorem Framed.chart_span (i : Fin T.count) (x : X) (hx : x ∈ (T.patch i).chart.source) :
    Submodule.span ℝ (Set.range (g.v i x) ∪ Set.range (g.w i x)) = ⊤ := by
  let l : TangentSpace 𝓘(ℝ,B × V) x →ₗ[ℝ] B × V :=
    (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) (T.patch i).chart x).toLinearMap
  have hl : Function.Surjective l := fun b =>
    ⟨D (B × V) (B × V) (T.patch i).chart.symm ((T.patch i).chart x) b,
     GraphVolume.forward_chart T i x hx b⟩
  have he := congrArg (Submodule.map l) (f.spans x)
  rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp,
    Submodule.map_top, LinearMap.range_eq_top.mpr hl] at he
  rw [show g.v i x = l ∘ U x from funext (f.first i x hx),
      show g.w i x = l ∘ W x from funext (f.second i x hx)]
  exact he

/-- In a real base chart the action of i is obtained by conjugation
with the differential of the chart. -/
def chartJ (A : VolumeAtlas σ τ) (i : Fin A.count) (s : S) : B →L[ℝ] B :=
  (D B B (A.patch i).chart s).comp
    ((Complex.I • ContinuousLinearMap.id ℝ B).comp
      (D B B (A.patch i).chart.symm ((A.patch i).chart s)))

theorem chartJ_inverse (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) (u : B) :
    D B B (A.patch i).chart.symm ((A.patch i).chart s) (chartJ A i s u) =
      Complex.I • D B B (A.patch i).chart.symm ((A.patch i).chart s) u :=
  GraphVolume.reverse_chart A i s hs _

def Framed.complexProjection : P.ComplexProjection where
  J := chartJ A
  square i s hs u := by
    change D B B (A.patch i).chart s
      (Complex.I • D B B (A.patch i).chart.symm ((A.patch i).chart s) (chartJ A i s u)) = _
    rw [chartJ_inverse i s hs, smul_smul, Complex.I_mul_I, neg_one_smul,
      map_neg, GraphVolume.forward_chart A i s hs]
  pair i s hs a x hx he j := by
    subst s
    rw [f.first _ _ hx j, f.second _ _ hx j]
    change chartJ A i (π x)
      (D (B × V) (B × V) (T.patch (P.patch i a)).chart x (U x j)).1 =
      (D (B × V) (B × V) (T.patch (P.patch i a)).chart x (W x j)).1
    refine (congrArg (chartJ A i (π x)) (f.projection hp i a x hx hs (U x j))).trans ?_
    refine Eq.trans ?_ (f.projection hp i a x hx hs (W x j)).symm
    erw [f.complex x j]
    simp only [chartJ, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, GraphVolume.reverse_chart A i (π x) hs]
  spans i a x hx := projected_span _ _ (f.chart_span _ x hx)

theorem Framed.inverseComplex : (f.complexProjection hp).InverseComplex :=
  fun i s hs u => chartJ_inverse i s hs u


variable [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] [Nonempty F]
    [BorelSpace B] [FiniteDimensional ℝ B] [FiniteDimensional ℂ B]
    [Measure.IsAddHaarMeasure τ]

include f hp in
/-- Push the source balance onto a smooth base atlas. The reference
measure of the base may be kept fixed, including for curves. -/
theorem Framed.pushforward (O : P.Transitions)
    (density : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (cf : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart (A.patch i).chart.source)
    (ci : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart.symm (A.patch i).chart.target) :
    ∃ (b : S → Module.Basis (Fin (Module.finrank ℝ B / 2)) ℂ B)
      (g₀ : Balanced A (Module.finrank ℝ B / 2)), FrameCharts g₀ b := by
  have jac : A.JacobianLaw := by
    apply A.jacobianLaw_of_continuous density
    intro i j
    apply contMDiffOn_iff_contDiffOn.mp
    refine ((cf j).of_le (by simp)).comp ((ci i).of_le (by simp) |>.mono ?_) ?_
    · exact fun _ ht => ht.1
    · exact fun _ ht => ht.2
  let d := f.complexProjection hp
  have hi := f.inverseComplex hp
  exact ⟨d.coherentBasis hi,d.coherentBalance O jac,d.coherentFrameCharts O jac hi ci density⟩

end FiberBlocks
end NonlinearBKNMorphism.Bochner
