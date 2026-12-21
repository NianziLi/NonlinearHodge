import NonlinearBKNMorphism.Geometry.Correspondence.ComomentForms
import NonlinearBKNMorphism.Geometry.Correspondence.SectionStokes

/-!
# Comoment forms in the balanced coordinates of a section

The coefficient map of an observable takes values in the dual of a
fixed base model. The compatibility assumption below compares that
model with the volume chart by a twice differentiable coordinate change.
This is a restriction on the model representatives. The symmetry of
the resulting derivative is then a theorem.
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

section Charts

variable {B : Type u} {S : Type w} {n : ℕ}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {atlas : VolumeAtlas μ ν}

/-- Transition to the fixed model for tangent representatives at the
points of a volume chart. Convergence of representatives in this model
does not follow just from smoothness as bundle-valued maps. -/
structure ModelChanges (atlas : VolumeAtlas μ ν) where
  coord : Fin atlas.count → B → B
  regular : ∀ i y, y ∈ (atlas.patch i).chart.target → ContDiffAt ℝ 2 (coord i) y
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) 1 (atlas.patch i).chart
    (atlas.patch i).chart.source
  agrees : ∀ i s, s ∈ (atlas.patch i).chart.source →
    fderiv ℝ (coord i) ((atlas.patch i).chart s) =
      Global.D B B (atlas.patch i).chart.symm ((atlas.patch i).chart s)

namespace ModelChanges
variable (b : ModelChanges atlas)

def matrix (i : Fin atlas.count) : S → B →L[ℝ] B :=
  fderiv ℝ (b.coord i) ∘ (atlas.patch i).chart

theorem smooth_matrix (i : Fin atlas.count) :
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) 1 (b.matrix i) (atlas.patch i).chart.source := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ (b.coord i)) (atlas.patch i).chart.target :=
    fun y hy => ((b.regular i y hy).fderiv_right (by norm_num)).contDiffWithinAt
  exact (contMDiffOn_iff_contDiffOn.mpr h).comp (b.smooth i)
    (fun _ hs => (atlas.patch i).chart.map_source hs)

/-- A constant coordinate vector in a volume chart is mapped back to
itself by the two tangent maps. -/
theorem inverse (i : Fin atlas.count) (s : S) (hs : s ∈ (atlas.patch i).chart.source)
    (a : B) : Global.D B B (atlas.patch i).chart s (b.matrix i s a) = a := by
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
  rw [matrix, Function.comp_apply, b.agrees i s hs]
  exact da

theorem matrix_symmetry (i : Fin atlas.count) (s : S) (hs : s ∈ (atlas.patch i).chart.source)
    (a t : B) :
    mvfderiv 𝓘(ℝ,B) (b.matrix i) s (b.matrix i s a) t =
      mvfderiv 𝓘(ℝ,B) (b.matrix i) s (b.matrix i s t) a := by
  let c := (atlas.patch i).chart
  have h := b.regular i _ (c.map_source hs)
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have eq : mvfderiv 𝓘(ℝ,B) (b.matrix i) s =
      (fderiv ℝ (fderiv ℝ (b.coord i)) (c s)).comp (Global.D B B c s) := by
    unfold mvfderiv matrix
    rw [mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.mpr hd) (atlas.chart_diff i s hs),
      mfderiv_eq_fderiv]
    rfl
  rw [eq]
  change fderiv ℝ (fderiv ℝ (b.coord i)) (c s) (Global.D B B c s (b.matrix i s a)) t =
    fderiv ℝ (fderiv ℝ (b.coord i)) (c s) (Global.D B B c s (b.matrix i s t)) a
  rw [b.inverse i s hs, b.inverse i s hs]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

end ModelChanges

end Charts

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}


variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    [FiniteDimensional ℝ B] {n : ℕ} [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {atlas : VolumeAtlas μ ν}
    {balanced : Balanced atlas n} {fr : S → Module.Basis (Fin n) ℂ B}
    (fc : FrameCharts balanced fr) (b : ModelChanges atlas)
    (reg : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs c))
    (par : ∀ x, ParallelAt c x)
    (ωX : Subfibrations.TwoForm (B × V) X)
    (ind : Induces g H (fun x => bilinear (Global.val ωX x)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)

include reg in
theorem smooth_kForm (i : Fin atlas.count) :
    ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (kForm c (b.matrix i))
      (P.f ⁻¹' (atlas.patch i).chart.source) := by
  have h := (b.smooth_matrix i).comp
    ((P.smooth.of_le (by simp)).contMDiffOn) (Set.mapsTo_preimage _ _)
  have r := reg.contMDiffOn.clm_comp h
  exact (r.add r).neg

/-- The same system of local Hamiltonians works for every smooth
section. The mixed derivative entering the two tests is symmetric. -/
def localPotentials (η : Subfibrations.TwoForm B S) (corr : Corrected c ωX η)
    (reg' : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs c))
    (par' : ∀ x, ParallelAt c x) (b' : ModelChanges atlas) :
    SectionPotentials fc (factors c hs ωX η corr (verticalModel g) ind hf hg) where
  h i := kForm c (b'.matrix i)
  smooth i := smooth_kForm c b' reg' i
  tests i x s he hsrc j := by
    subst s
    let v := balanced.v i (P.f x) j
    let w := balanced.w i (P.f x) j
    let r := fr (P.f x) j
    have hv : b'.matrix i (P.f x) v = r := by
      rw [ModelChanges.matrix, Function.comp_apply, b'.agrees i _ hsrc]
      exact fc.first i _ hsrc j
    have hw : b'.matrix i (P.f x) w = Complex.I • r := by
      rw [ModelChanges.matrix, Function.comp_apply, b'.agrees i _ hsrc]
      exact fc.second i _ hsrc j
    have hd := ((b'.smooth_matrix i).contMDiffAt
      ((atlas.patch i).chart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
    have symm := b'.matrix_symmetry i _ hsrc v w
    rw [hv, hw] at symm
    exact (par' x).chartTests hs (verticalModel g x) (b'.matrix i) r v w hd hv hw symm

open Coupling.Global

variable [CompactSpace S] [BorelSpace B] [OpensMeasurableSpace S] [Measure.IsAddHaarMeasure ν]

include fc b reg par ind hf hg in
/-- Corollary 4.19 for presentations with parallel comoment, a closed
extension and compatible base coordinates. The correction is obtained
on the base before the section is chosen. Neither scalar trace
continuity, Hamiltonian paths nor a primitive enter as hypotheses. -/
theorem section_hodge_of_closed
    (proj : Submersion (B × V) B V P.f)
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (blockSmooth : Subfibrations.SmoothTwo (total (B × V) P.f (block ωX (lift (P := P) H))))
    (momentSmooth : Subfibrations.SmoothTwo (total (B × V) P.f (realPotential c)))
    (cover : HamiltonianCover V P.f ωX (lift (P := P) H) (realPotential c))
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hn : 0 < n) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ degree μ fr
          (sectionForm u (fun x => bilinear (Global.val ωX x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := by
  obtain ⟨η,⟨hη,hc⟩,uniq⟩ :=
    correction c ωX ind proj smooth closed blockSmooth momentSmooth cover
  refine ⟨η,⟨hη,hc,?_⟩,fun τ ht => uniq τ ⟨ht.1,ht.2.1⟩⟩
  intro u
  exact SectionPotentials.of_presentation u A D c ωX η ind smooth hη hc hf hg fc
    (localPotentials c hs fc ωX ind hf hg η hc reg par b) hA hD hn

end NonlinearBKNMorphism.Graphs.Hamiltonian
