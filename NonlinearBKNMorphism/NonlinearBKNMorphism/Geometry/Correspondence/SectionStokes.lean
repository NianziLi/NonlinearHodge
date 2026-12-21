import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection
import NonlinearBKNMorphism.Geometry.Correspondence.GraphStokes
import NonlinearBKNMorphism.Analysis.Bochner.GlobalEnergy

/-!
# Stokes for the comoment of a section

In a balanced chart evaluate the comoment on a constant base vector.
The ordinary differential of its pullback along the section splits into
a horizontal derivative and a vertical Hamiltonian pairing. These two
terms compute the divergence of the field dual to the one-form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

namespace FrameCharts

variable {B : Type u} {S : Type w} {n : ℕ}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {atlas : VolumeAtlas μ ν}
    {balanced : Balanced atlas n} {fr : S → Module.Basis (Fin n) ℂ B}
    (fc : FrameCharts balanced fr)

omit [NormedSpace ℂ B] in
private theorem rechart (i : Fin atlas.count) (s : S) (hs : s ∈ (atlas.patch i).chart.source)
    (a : B) :
    mvfderiv 𝓘(ℝ,B) (atlas.patch i).chart s
      (Global.D B B (atlas.patch i).chart.symm ((atlas.patch i).chart s) a) = a := by
  let c := (atlas.patch i).chart
  have hy := c.map_source hs
  have eq : c ∘ c.symm =ᶠ[𝓝 (c s)] id :=
    Filter.eventually_of_mem (c.open_target.mem_nhds hy) fun t ht => c.right_inv ht
  have de := eq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c (c.symm (c s)) := by
    rw [c.left_inv hs]
    exact atlas.chart_diff i s hs
  rw [mfderiv_comp _ hd (atlas.inverse_diff i _ hy), mfderiv_id] at de
  have da := DFunLike.congr_fun de a
  change Global.D B B c (c.symm (c s)) (Global.D B B c.symm (c s) a) = a at da
  rw [c.left_inv hs] at da
  exact da

/-- Base Stokes is the horizontal trace formula with no vertical
variables. Both coordinate vectors are recovered by the chain rule. -/
def onBase : HorizontalBalance (n := n) atlas B atlas.dim
    (fun s r => fr s r) (fun s r => Complex.I • fr s r) where
  b := atlas.basis
  D := balanced.D
  v := balanced.v
  w := balanced.w
  closed := balanced.closed
  smooth := balanced.smooth
  inverse i s hs T := by
    rw [balanced.inverse i s hs T]
    apply Finset.sum_congr rfl
    intro r _
    simp only [VolumeAtlas.coordVector]
    rw [← fc.second i s hs r, ← fc.first i s hs r, rechart i s hs, rechart i s hs]

end FrameCharts

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}


variable {n : ℕ} [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {atlas : VolumeAtlas μ ν}
    {balanced : Balanced atlas n} {fr : S → Module.Basis (Fin n) ℂ B}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (u : SmoothSection B V P.f)
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {hs : SmoothConjugateField P θbar}

/-- Local comoments are defined on the original bundle, prior to
restriction to any section. -/
structure SectionPotentials (fc : FrameCharts balanced fr)
    (d : FactorData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (fiberHermitian P g) (verticalModel g) Ω ζ L) where
  h : Fin atlas.count → X → B →L[ℝ] ℝ
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (h i)
    (P.f ⁻¹' (atlas.patch i).chart.source)
  tests : ∀ i (x : X) (s : S), P.f x = s → s ∈ (atlas.patch i).chart.source → ∀ j,
    ChartTests ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      x (fr s j) (h i) (fiberHermitian P g x) (verticalModel g x)
      (d.dir x (fr s j)) (balanced.v i s j) (balanced.w i s j)

namespace SectionPotentials

variable {fc : FrameCharts balanced fr}
    {d : FactorData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (fiberHermitian P g) (verticalModel g) Ω ζ L}
    (p : SectionPotentials fc d)

local notation "d₀" => (fun (s : S) (i : Fin n) => d.dir (u.map s) (fr s i))

/-- The pulled-back comoment and its overlap conditions are obtained
directly from the values of the two Hamiltonian germs. -/
def form : fc.onBase.Form where
  α i y := p.h i (u.map ((atlas.patch i).chart.symm y))
  smooth i y hy := by
    have hm : Set.MapsTo (u.map ∘ (atlas.patch i).chart.symm) (atlas.patch i).chart.target
        (P.f ⁻¹' (atlas.patch i).chart.source) := by
      intro z hz
      simp only [Set.mem_preimage, Function.comp_apply, u.right]
      exact (atlas.patch i).chart.map_target hz
    have hs' := ((p.smooth i).comp ((u.smooth.comp_contMDiffOn
      (fc.smooth i)).of_le (by simp)) hm)
    exact (contMDiffOn_iff_contDiffOn.mp hs').contDiffAt
      ((atlas.patch i).chart.open_target.mem_nhds hy)
  p s j := (d₀ s j).μ (d₀ s j).kx
  q s j := (d₀ s j).μ (d₀ s j).ky
  first i s hs' j := by
    rw [(atlas.patch i).chart.left_inv hs']
    obtain ⟨_,_,hy⟩ := p.tests i _ _ (u.right s) hs' j
    exact hy.value
  second i s hs' j := by
    rw [(atlas.patch i).chart.left_inv hs']
    obtain ⟨_,hx,_⟩ := p.tests i _ _ (u.right s) hs' j
    exact hx.value

theorem differential (i : Fin atlas.count) (s : S) (hs' : s ∈ (atlas.patch i).chart.source)
    (r b w : B) {z : L (u.map s)} {m : ℝ}
    (hh : HamiltonianJet ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      (u.map s) b (fiberHermitian P g (u.map s))
      (verticalModel g (u.map s)) (d.dir (u.map s) r) z m (fun y => p.h i y w)) :
    fderiv ℝ ((p.form u).α i) ((atlas.patch i).chart s)
      (mvfderiv 𝓘(ℝ,B) (atlas.patch i).chart s b) w =
      Transgression.symp ((verticalModel g (u.map s)).toEuclidean (realDerivative u H s b))
        ((d.dir (u.map s) r).ev z) + m := by
  have he := graph_differential (h := fun _ => (0 : ℝ)) w (atlas.chart_diff i s hs')
    (u.smooth.mdifferentiable (by decide) s)
    (((p.form u).smooth i _ ((atlas.patch i).chart.map_source hs')).differentiableAt one_ne_zero)
    mdifferentiableAt_const hh.diff
    (by
      filter_upwards [(atlas.patch i).chart.open_source.mem_nhds hs'] with y hy
      simp only [form, (atlas.patch i).chart.left_inv hy, zero_add]) b
  rw [he]
  have hd : du u s b = (realDerivative u H s b).val +
      ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ)).lift (u.map s) b := by
    rw [shifted_unshift, realDerivative_apply, sub_add_cancel]
  change mvfderiv 𝓘(ℝ,B) (fun _ : S => (0 : ℝ)) s b +
    mvfderiv 𝓘(ℝ,B × V) (fun y => p.h i y w) (u.map s) (du u s b) = _
  rw [hd, map_add, hh.vertical, hh.parallel, mvfderiv_const]
  exact zero_add _

variable (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)

local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))
local notation "C₀" => sectionComponents P u A D θ θbar fr e₀

omit [MeasurableSpace B] [MeasurableSpace S] in
include hA hD in
theorem velocities (s : S) (j : Fin n) :
    (verticalModel g (u.map s)).toEuclidean (realDerivative u H s (fr s j)) =
      (C₀ s j).p + (C₀ s j).q ∧
    (verticalModel g (u.map s)).toEuclidean (realDerivative u H s (Complex.I • fr s j)) =
      Complex.I • ((C₀ s j).p - (C₀ s j).q) := by
  let m := verticalModel g (u.map s)
  have hp : (C₀ s j).p = m.toEuclidean (partialReal P u H s (fr s j)) := by
    change fiberCoordinates m (partialOp P u A s (fr s j)) = _
    rw [partialOp_real P u H A hA]
    rfl
  have hq : (C₀ s j).q = m.toEuclidean (dbarReal P u H s (fr s j)) := by
    change fiberCoordinates m (dbar P u D s ⟨incl01 (fr s j),fr s j,rfl⟩) = _
    rw [dbar_real P u H D hD]
    rfl
  rw [hp,hq,← derivative_decomposition P u H s (fr s j),
    ← derivative_decomposition P u H s (Complex.I • fr s j),
    partialReal_complex,dbarReal_conjugate]
  constructor
  · exact map_add m.toEuclidean _ _
  · rw [map_add, map_neg, m.complex, m.complex, smul_sub, sub_eq_add_neg]

include hA hD in
theorem trace_eq (i : Fin atlas.count) (s : S) (hs' : s ∈ (atlas.patch i).chart.source) :
    (p.form u).trace i s = Frame.divergence C₀ d₀ s := by
  apply Finset.sum_congr rfl
  intro j _
  let r := fr s j
  obtain ⟨δ,tx,ty⟩ := p.tests i (u.map s) s (u.right s) hs' j
  have hx := p.differential u i s hs' r r _ tx
  have hy := p.differential u i s hs' r (Complex.I • r) _ ty
  obtain ⟨h₀,h₁⟩ := velocities (g := g) (fr := fr) (θ := θ) (θbar := θbar) u A D hA hD s j
  dsimp only [r] at hx hy
  rw [h₀] at hx
  rw [h₁] at hy
  refine (congrArg₂ (· - ·) hx hy).trans ?_
  let d' := d₀ s j
  let v := C₀ s j
  change Transgression.symp (v.p + v.q) (d'.ev d'.ky) + (Transgression.alongX d' + δ) -
      (Transgression.symp (Complex.I • (v.p - v.q)) (d'.ev d'.kx) +
        (Transgression.alongY d' + δ)) = d'.dAlpha v.p v.q
  unfold Direction.dAlpha Direction.xDerivative Direction.yDerivative
    Transgression.symp Transgression.alongX Transgression.alongY
  abel

variable [FiniteDimensional ℝ B] [BorelSpace B] [OpensMeasurableSpace S]
    [Measure.IsAddHaarMeasure ν]

include hA hD p in
/-- The pullback trace has one sign for a flat section. -/
theorem flat_higgs (h : IsFlat u (totalConnection P H θ θbar hs)) :
    IsHiggsSection P u D θ := by
  have hf := (flat_iff_frame P u A D θ θbar fr e₀
    (totalConnection_spec P H A D θ θbar hs hA hD)).mp h
  have comp := section_compatible g u H Ω A D θ θbar hs ζ d fr
  have eq (s : S) : 4 * Frame.doublePrime C₀ s = -2 * Frame.divergence C₀ d₀ s := by
    have z := Frame.harmonic_anomaly C₀ (fun _ => ⊥) d₀ comp s
    rw [Frame.normal_bot, Frame.anomaly_bot, Pi.zero_apply, sub_zero, Frame.flat_conjugate C₀ hf] at z
    exact z
  have hz := (p.form u).vanish (Frame.divergence C₀ d₀)
    (fun i s hi => (p.trace_eq u A D hA hD i s hi).symm) (fun s => by
      have nn : 0 ≤ Frame.doublePrime C₀ s := Finset.sum_nonneg fun i _ =>
        show 0 ≤ (C₀ s i).doublePrime from add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith only [nn,eq s])
  exact (higgs_iff_frame P u A D θ θbar fr e₀).mpr
    ((Frame.double_zero_iff C₀).mp fun s => by linarith only [hz s,eq s])

variable [CompactSpace S]

local notation "ζ₀" => (fun s a b => ζ s a b)

include hA hD p in
/-- Section criterion in terms of chart comoments. -/
theorem criterion (hn : 0 < n)
    (hρ : Continuous (fun s => contraction (fr s) (sectionForm u Ω s - ζ₀ s))) :
    IsFlat u (totalConnection P H θ θbar hs) ↔
      IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u Ω - ζ₀) = 0 := by
  let _ := atlas.openPos
  let _ := atlas.locallyFinite fc.density
  have hθ := section_compatible g u H Ω A D θ θbar hs ζ d fr
  have hw := section_induces g H Ω θ θbar hs ζ d
  have ho := section_kahler g u H Ω A D θ θbar fr e₀ d₀ ζ₀ hA hD hw
    (fun s => fiberCoordinates_norm (verticalModel g (u.map s))) hθ
    (fun s j => d.curvature (u.map s) (fr s j)) (fun s j => by
      have q := d.coupling (u.map s) (fr s j)
      rw [shifted_unshift, shifted_unshift, u.right] at q
      exact q)
  have test (hg : IsHiggsSection P u D θ) : IsFlat u (totalConnection P H θ θbar hs) ↔
      degree μ fr (sectionForm u Ω - ζ₀) = 0 := by
    have hh := (higgs_iff_frame P u A D θ θbar fr e₀).mp hg
    have zero : Frame.doublePrime C₀ = 0 := funext ((Frame.double_zero_iff C₀).mpr hh)
    have hp : Continuous (Frame.prime C₀) := by
      refine hρ.congr fun s => ?_
      simpa only [zero, Pi.zero_apply, sub_zero] using (ho s).symm
    have hq : Continuous (Frame.doublePrime C₀) := by rw [zero]; exact continuous_const
    have e : (∫ s, Frame.prime C₀ s ∂μ) - (∫ s, Frame.doublePrime C₀ s ∂μ) =
        (n : ℝ) * degree μ fr (sectionForm u Ω - ζ₀) :=
      Frame.integrate_degree μ C₀ hn _ hp hq ho
    rw [flat_iff_frame P u A D θ θbar fr e₀ (totalConnection_spec P H A D θ θbar hs hA hD)]
    exact ((Frame.degree_criterion hn hp e).2 hh).2
  constructor
  · intro hf
    have hh := p.flat_higgs u A D hA hD hf
    exact ⟨hh,(test hh).mp hf⟩
  · exact fun ⟨hh,hz⟩ => (test hh).mpr hz


variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [∀ x, IsScalarTower ℝ ℂ (L x)] {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

/-- Corollary 4.19 in adapted charts. The scalar regularity of the
degree, the dual field and the trace of its derivative are derived.
The chart tests allow the same coordinate-change term in both
directions of the comoment differential. -/
theorem of_presentation
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (ωX : Subfibrations.TwoForm (B × V) X) (η : Subfibrations.TwoForm B S)
    (ind : Induces g H (fun x => bilinear (Global.val ωX x)))
    (smooth : Subfibrations.SmoothTwo ωX) (hη : Subfibrations.SmoothTwo η)
    (corr : Corrected c ωX η) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (fc : FrameCharts balanced fr)
    (q : SectionPotentials fc (factors c hs ωX η corr (verticalModel g) ind hf hg))
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hn : 0 < n) :
    IsFlat u (totalConnection P H θ θbar hs) ↔
      IsHiggsSection P u D θ ∧
        degree μ fr (sectionForm u (fun x => bilinear (Global.val ωX x)) -
          (fun s a b => Global.val η s ![a,b])) = 0 :=
  q.criterion u A D hA hD hn (corrected_trace ωX u η fc smooth hη)

end SectionPotentials
end NonlinearBKNMorphism.Graphs.Hamiltonian
