import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Geometry.Graphs.Correspondence
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Flat morphisms in the suspension charts

The monodromy description of a map uses one equivariant holomorphic map
of the reference fibers. Its counterpart in Section 6 involves the real
differential of a smooth map of total spaces. We use a connected smooth
realization of the path-class cover and local flat product coordinates
on each bundle. No correspondence on the spaces of maps is assumed.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open Filter
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u v w z z' v'

section Regularity
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace D N]

section Complex
variable [NormedSpace ℂ E] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ D]
    {f : M → N}

theorem complex_iff (x : M) (hr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,D) f x) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,D) f x ↔
    ∀ v : E, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f x (Complex.I • v) =
      Complex.I • (show D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f x v) := by
  let p := chartAt E x x
  let g := chartAt D (f x) ∘ f ∘ (chartAt E x).symm
  have hw : DifferentiableWithinAt ℝ g (Set.range (id : E → E)) p :=
    hr.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  have hd : (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f x) = fderiv ℝ g p := by
    unfold mfderiv
    rw [ite_eq_left hr]
    change fderivWithin ℝ g (Set.range (id : E → E)) p = _
    rw [Set.range_id, fderivWithin_univ]
  change _ ↔ ∀ v : E, (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f x) (Complex.I • v) =
    Complex.I • (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f x) v
  rw [hd]
  constructor
  · intro h v
    have hc : DifferentiableWithinAt ℂ g (Set.range (id : E → E)) p :=
      h.differentiableWithinAt_writtenInExtChartAt
    rw [Set.range_id, differentiableWithinAt_univ] at hc
    rw [(hc.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact map_smul (fderiv ℂ g p) Complex.I v
  · exact mdifferentiableAt_of_complex_realChartDerivative hr.continuousAt hw

theorem real_smooth [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,D) 1 N]
    (h : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,D) f) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ f := by
  let _ := FiniteDimensional.completeSpace ℂ D
  intro x
  let e := chartAt E x
  let d := chartAt D (f x)
  let U := e.target ∩ e.symm ⁻¹' (f ⁻¹' d.source)
  have ho : IsOpen U := e.symm.isOpen_inter_preimage (d.open_source.preimage h.continuous)
  have hx : e x ∈ U := by
    refine ⟨e.map_source (mem_chart_source _ _), ?_⟩
    change f (e.symm (e x)) ∈ d.source
    rw [e.left_inv (mem_chart_source _ _)]
    exact mem_chart_source _ _
  have hg : DifferentiableOn ℂ (d ∘ f ∘ e.symm) U := by
    intro z hz
    have he : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℂ,E)) x).symm.mdifferentiableAt hz.1
    have hd : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D) d (f (e.symm z)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,D)) (f x)).mdifferentiableAt hz.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hd.comp z ((h _).comp z he))).differentiableWithinAt
  have sm : ContDiffAt ℂ ∞ (d ∘ f ∘ e.symm) (e x) :=
    ((MultiComplexRegularity.differentiableOn_analyticOnNhd ho hg).contDiffOn ho.uniqueDiffOn).contDiffAt
      (ho.mem_nhds hx)
  exact contMDiffAt_iff.mpr ⟨(h x).continuousAt, (sm.restrict_scalars ℝ).contDiffWithinAt⟩
end Complex

theorem locally_constant [IsManifold 𝓘(ℝ,E) 1 M] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [IsManifold 𝓘(ℂ,D) 1 N]
    {f : M → N} (h : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,D) f)
    (hz : ∀ x, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f x = 0) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let e := chartAt E x
  let d := chartAt D (f x)
  let U := e.target ∩ e.symm ⁻¹' (f ⁻¹' d.source)
  have ho : IsOpen U := e.symm.isOpen_inter_preimage (d.open_source.preimage h.continuous)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : f x ∈ d.source := mem_chart_source _ _
  have hu : e x ∈ U := ⟨e.map_source hx, by simpa [e.left_inv hx] using hy⟩
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hu)
  let g := d ∘ f ∘ e.symm
  have h' (z : E) (hzu : z ∈ U) : DifferentiableAt ℝ g z ∧ fderiv ℝ g z = 0 := by
    have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℝ,E)) x).symm.mdifferentiableAt hzu.1
    have hd : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) d (f (e.symm z)) :=
      by
        have hc : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,D) d (f (e.symm z)) :=
          (mdifferentiable_chart (I := 𝓘(ℂ,D)) (f x)).mdifferentiableAt hzu.2
        have ht := hc.differentiableWithinAt_writtenInExtChartAt
        change DifferentiableWithinAt ℂ _ (Set.range (id : D → D)) _ at ht
        rw [Set.range_id, differentiableWithinAt_univ] at ht
        rw [mdifferentiableAt_iff]
        exact ⟨hc.continuousAt, (ht.restrictScalars ℝ).differentiableWithinAt⟩
    refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hd.comp z ((h _).comp z he)), ?_⟩
    have heq : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) g z = 0 := by
      unfold g
      rw [mfderiv_comp z hd ((h _).comp z he), mfderiv_comp z (h _) he, hz]
      ext v
      simp
    rw [mfderiv_eq_fderiv] at heq
    exact heq
  filter_upwards [e.open_source.mem_nhds hx, (h x).continuousAt.preimage_mem_nhds
    (d.open_source.mem_nhds hy), (e.continuousAt hx).preimage_mem_nhds
    (Metric.ball_mem_nhds _ hr)] with y hye hyd hball
  apply d.injOn hyd hy
  have heq := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (e x) r).isPreconnected
    (fun z hz' => (h' z (hrU hz')).1.differentiableWithinAt)
    (fun z hz' => (h' z (hrU hz')).2) hball (Metric.mem_ball_self hr)
  simpa only [g, Function.comp_apply, e.left_inv hx, e.left_inv hye] using heq

end Regularity

local instance (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}} {L M : ReductiveOfKahlerType K}
    {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
    {Y : Type z} {T : Type z'}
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
    [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace W T] [IsManifold 𝓘(ℝ, W) ∞ T]
    {P : ComplexFiberBundleOver B V X S Y}
    {Q : ComplexFiberBundleOver B W Z S T}
    {H : Horizontal P} {G : Horizontal Q}
    {R : Type*} [TopologicalSpace R] [ChartedSpace B R]

/-- A smooth realization of the cover of path classes. Germs of local
sections suffice. The model space is the one used on the base. -/
structure CoverAtlas (K : KahlerBase.{u}) (B R S : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R]
    [TopologicalSpace S] [ChartedSpace B S] where
  label : R ≃ K.Cover
  base : K.S.carrier ≃ S
  branch : R → S → R
  center : ∀ p, branch p (base (label p).1.as) = p
  right : ∀ p, ∀ᶠ s in 𝓝 (base (label p).1.as), base (label (branch p s)).1.as = s
  left : ∀ p, ∀ᶠ q in 𝓝 p, branch p (base (label q).1.as) = q
  smooth : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (fun p => base (label p).1.as)
  local_smooth : ∀ p, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (branch p) (base (label p).1.as)

namespace CoverAtlas

variable (D : CoverAtlas K B R S)
def π (p : R) := D.base (D.label p).1.as

open CategoryTheory in
theorem transitive {p q : K.Cover} (h : p.1.as = q.1.as) :
    ∃ γ : K.PiOne, K.deck γ p = q := by
  rcases p with ⟨⟨a⟩,p⟩
  rcases q with ⟨⟨b⟩,q⟩
  change a = b at h
  subst b
  refine ⟨⟨p ≫ inv q, q ≫ inv p, by simp, by simp⟩, ?_⟩
  change (Sigma.mk _ ((q ≫ inv p) ≫ p) : K.Cover) = _
  simp

/-- The map from a product chart to the total space is the original
diagonal quotient followed by its identification with the given bundle. -/
def display (D : CoverAtlas K B R S) (e : L.Total ≃ X) (p : R) (y : L.Y.carrier) : X :=
  e (L.bracket (D.label p) y)

end CoverAtlas

variable {D : CoverAtlas K B R S}

/-- A flat product atlas on a single geometric bundle. Its derivatives
identify the horizontal lift and the complex structure of the vertical
kernel. The reading map is the fiber coordinate in the sheet at p. -/
structure Development (D : CoverAtlas K B R S) (L : ReductiveOfKahlerType K)
    (H : Horizontal P) where
  e : L.Total ≃ X
  over : ∀ p y, P.f (D.display e p y) = D.π p
  smooth : ContMDiff (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) 𝓘(ℝ,B × V) ∞
    (Function.uncurry (D.display e))
  read : R → X → L.Y.carrier
  inverse : ∀ p, ∀ᶠ q in 𝓝 p, ∀ y, read p (D.display e q y) = y
  regular : ∀ p y, ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,L.Y.model) ∞ (read p) (D.display e p y)
  parallel : ∀ p y (v : B), mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) (fun q => D.display e q y) p v =
    H.lift (D.display e p y) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v)
  complex : ∀ p y (v : L.Y.model) (w : verticalSpace B V P.f (D.display e p y)),
    mfderiv 𝓘(ℝ,L.Y.model) 𝓘(ℝ,B × V) (D.display e p) y v = w.val →
    mfderiv 𝓘(ℝ,L.Y.model) 𝓘(ℝ,B × V) (D.display e p) y (Complex.I • v) =
      (P.J (D.display e p y) w).val

namespace Development
variable (d : Development D L H)

abbrev showPoint : R → L.Y.carrier → X := D.display d.e

theorem onto (x : X) : ∃ p y, d.showPoint p y = x := by
  obtain ⟨z,rfl⟩ := d.e.surjective x
  refine Quot.inductionOn z ?_
  rintro ⟨p,y⟩
  refine ⟨D.label.symm p,y,?_⟩
  simp only [showPoint, CoverAtlas.display, D.label.apply_symm_apply]
  rfl

theorem deck (p : R) (γ : K.PiOne) (y : L.Y.carrier) :
    d.showPoint p y =
      d.showPoint (D.label.symm (K.deck γ (D.label p))) (L.act (L.ρ γ) y) := by
  simp only [showPoint, CoverAtlas.display, D.label.apply_symm_apply]
  exact congrArg d.e (Quot.sound (r := L.diagonal) ⟨γ,rfl⟩)

theorem at_fiber (p : R) (x : X) (h : P.f x = D.π p) :
    ∃ y, d.showPoint p y = x := by
  obtain ⟨q,y,rfl⟩ := d.onto x
  rw [show P.f (d.showPoint q y) = D.π q from d.over q y] at h
  obtain ⟨γ,hγ⟩ := CoverAtlas.transitive (p := D.label q) (q := D.label p) (D.base.injective h)
  exact ⟨L.act (L.ρ γ) y, by simpa only [hγ, D.label.symm_apply_apply] using (d.deck q γ y).symm⟩

theorem read_show (p : R) (y : L.Y.carrier) : d.read p (d.showPoint p y) = y :=
  (d.inverse p).self_of_nhds y

theorem injective (p : R) : Function.Injective (d.showPoint p) :=
  Function.LeftInverse.injective (d.read_show p)

theorem show_read (p : R) (x : X) (h : P.f x = D.π p) :
    d.showPoint p (d.read p x) = x := by
  obtain ⟨y,rfl⟩ := d.at_fiber p x h
  rw [d.read_show]

theorem representative (p : R) (y : L.Y.carrier) :
    ∀ᶠ x in 𝓝 (d.showPoint p y), d.showPoint (D.branch p (P.f x)) (d.read p x) = x := by
  have ht : Tendsto P.f (𝓝 (d.showPoint p y)) (𝓝 (D.π p)) := by
    rw [← show P.f (d.showPoint p y) = D.π p from d.over p y]
    exact P.smooth.continuous.continuousAt
  have ha : Tendsto (D.branch p) (𝓝 (D.π p)) (𝓝 p) := by
    have he := (D.local_smooth p).continuousAt
    rw [ContinuousAt, D.center] at he
    exact he
  filter_upwards [ht.eventually (D.right p), ht.eventually (ha.eventually (d.inverse p))]
    with x hx hr
  obtain ⟨t,ht⟩ := d.at_fiber (D.branch p (P.f x)) x hx.symm
  have e : d.read p x = t := (congrArg (d.read p) ht.symm).trans (hr t)
  exact e.symm ▸ ht

theorem base_smooth (p : R) (y : L.Y.carrier) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ (fun q => d.showPoint q y) p :=
  (d.smooth (p,y)).comp (f := fun q => (q,y)) p
    (contMDiffAt_id.prodMk contMDiffAt_const)

theorem fiber_smooth (p : R) (y : L.Y.carrier) :
    ContMDiffAt 𝓘(ℝ,L.Y.model) 𝓘(ℝ,B × V) ∞ (d.showPoint p) y :=
  (d.smooth (p,y)).comp (f := fun u => (p,u)) y
    (contMDiffAt_const.prodMk contMDiffAt_id)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [T2Space S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ, B) 1 S] in
theorem base_onto (p : R) : Function.Surjective
    (show B →L[ℝ] B from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p) := by
  have he : D.π ∘ D.branch p =ᶠ[𝓝 (D.π p)] id := D.right p
  have hh := he.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hπ : MDifferentiable 𝓘(ℝ,B) 𝓘(ℝ,B) D.π := D.smooth.mdifferentiable (by decide)
  have hbr : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (D.branch p) (D.π p) :=
    (D.local_smooth p).mdifferentiableAt (by decide)
  rw [mfderiv_comp _ (hπ _) hbr, mfderiv_id] at hh
  let a : R → B →L[ℝ] B := fun q => mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π q
  intro v
  refine ⟨mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.branch p) (D.π p) v,?_⟩
  have t : a (D.branch p (D.π p)) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.branch p) (D.π p) v) = v := DFunLike.congr_fun hh v
  rw [show D.branch p (D.π p) = p from D.center p] at t
  exact t

def vf (p : R) (y : L.Y.carrier) (v : L.Y.model) :
    verticalSpace B V P.f (d.showPoint p y) :=
  ⟨mfderiv 𝓘(ℝ,L.Y.model) 𝓘(ℝ,B × V) (d.showPoint p) y v, by
    have hf : P.f ∘ d.showPoint p = fun _ => D.π p := funext (d.over p)
    have h := mfderiv_comp y (P.smooth.mdifferentiable (by decide) (d.showPoint p y))
      ((d.fiber_smooth p y).mdifferentiableAt (by decide))
    rw [hf, mfderiv_const] at h
    exact DFunLike.congr_fun h.symm v⟩

theorem vf_complex (p : R) (y : L.Y.carrier) (v : L.Y.model) :
    d.vf p y (Complex.I • v) = P.J (d.showPoint p y) (d.vf p y v) :=
  Subtype.ext (d.complex p y v _ rfl)

theorem vf_injective (p : R) (y : L.Y.carrier) : Function.Injective (d.vf p y) := by
  have he : d.read p ∘ d.showPoint p = id := funext (d.read_show p)
  have eq := mfderiv_comp y ((d.regular p y).mdifferentiableAt (by decide))
    ((d.fiber_smooth p y).mdifferentiableAt (by decide))
  rw [he, mfderiv_id] at eq
  exact Function.LeftInverse.injective
    (g := fun v : verticalSpace B V P.f (d.showPoint p y) =>
      (show L.Y.model from mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,L.Y.model) (d.read p) (d.showPoint p y) v.val))
    (fun v => DFunLike.congr_fun eq.symm v)

theorem vf_surjective (p : R) (y : L.Y.carrier) : Function.Surjective (d.vf p y) := by
  let x := d.showPoint p y
  let e := Function.uncurry d.showPoint
  let t (a : X) := ((D.branch p ∘ P.f) a, d.read p a)
  have tx : t x = (p,y) := Prod.ext
    ((congrArg (D.branch p) (d.over p y)).trans (D.center p)) (d.read_show p y)
  have h₁ : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (D.branch p) (P.f x) := by
    rw [show P.f x = D.π p from d.over p y]
    exact (D.local_smooth p).mdifferentiableAt (by decide)
  have h₂ : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,L.Y.model) (d.read p) x :=
    (d.regular p y).mdifferentiableAt (by decide)
  have h₃ := P.smooth.mdifferentiable (by decide) x
  have h₄ : MDifferentiable (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) 𝓘(ℝ,B × V) e :=
    d.smooth.mdifferentiable (by decide)
  have hl : e ∘ t =ᶠ[𝓝 x] id := d.representative p y
  have eq := hl.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
  let a (p : R × L.Y.carrier) : (B × L.Y.model) →L[ℝ] (B × V) :=
    mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) 𝓘(ℝ,B × V) e p
  intro v
  let w : L.Y.model := mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,L.Y.model) (d.read p) x v.val
  refine ⟨w, Subtype.ext ?_⟩
  have ht : MDifferentiableAt 𝓘(ℝ,B × V) (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) t x :=
    (h₁.comp x h₃).prodMk h₂
  rw [mfderiv_comp x (h₄ (t x)) ht, mfderiv_id] at eq
  have ht' : mfderiv 𝓘(ℝ,B × V) (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) t x v.val = (0,w) := by
    unfold t
    erw [mfderiv_prodMk (h₁.comp x h₃) h₂, mfderiv_comp x h₁ h₃]
    refine Prod.ext ?_ rfl
    have hzero : mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B) P.f x v.val = 0 := v.property
    change mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.branch p) (P.f x) _ = 0
    exact (congrArg (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.branch p) (P.f x)) hzero).trans (map_zero _)
  have ha : a (t x) (mfderiv 𝓘(ℝ,B × V) (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) t x v.val) = v.val :=
    DFunLike.congr_fun eq v.val
  rw [ht',tx] at ha
  have h' := mfderiv_comp y (f := fun u => (p,id u)) (h₄ (p,y))
    ((mdifferentiableAt_const (I := 𝓘(ℝ,L.Y.model)) (I' := 𝓘(ℝ,B))).prodMk mdifferentiableAt_id)
  erw [mfderiv_prodMk (mdifferentiableAt_const (I := 𝓘(ℝ,L.Y.model)) (I' := 𝓘(ℝ,B))) mdifferentiableAt_id, mfderiv_const, mfderiv_id] at h'
  exact (DFunLike.congr_fun h' w).trans ha


variable (c : Development D M G)

theorem fiber_chain (F : SmoothMorphism P Q) (p : R) {φ : L.Y.carrier → M.Y.carrier}
    (hφ : MDifferentiable 𝓘(ℝ,L.Y.model) 𝓘(ℝ,M.Y.model) φ)
    (he : ∀ y, F.map (d.showPoint p y) = c.showPoint p (φ y)) (y : L.Y.carrier)
    (v : L.Y.model) :
    (F.dv (d.showPoint p y) (d.vf p y v)).val =
      (c.vf p (φ y) (mfderiv 𝓘(ℝ,L.Y.model) 𝓘(ℝ,M.Y.model) φ y v)).val := by
  have h := mfderiv_comp y (F.smooth.mdifferentiable (by decide) (d.showPoint p y))
    ((d.fiber_smooth p y).mdifferentiableAt (by decide))
  have hh : F.map ∘ d.showPoint p = c.showPoint p ∘ φ := funext he
  rw [hh, mfderiv_comp y ((c.fiber_smooth p (φ y)).mdifferentiableAt (by decide))
    (hφ y)] at h
  exact DFunLike.congr_fun h.symm v

theorem complex_val (p : R) {z : M.Y.carrier} {a : Z} (ha : a = c.showPoint p z)
    (w : verticalSpace B W Q.f a) (v : M.Y.model)
    (hw : w.val = (c.vf p z v).val) :
    (Q.J a w).val = (c.vf p z (Complex.I • v)).val := by
  subst a
  rw [show w = c.vf p z v from Subtype.ext hw, c.vf_complex]

/-- The Cauchy-Riemann test on the vertical kernel agrees with
complex differentiability on the reference fiber. -/
theorem fiber_test (F : SmoothMorphism P Q) (p : R) {φ : L.Y.carrier → M.Y.carrier}
    (hφ : MDifferentiable 𝓘(ℝ,L.Y.model) 𝓘(ℝ,M.Y.model) φ)
    (he : ∀ y, F.map (d.showPoint p y) = c.showPoint p (φ y)) :
    (∀ y a, F.dv (d.showPoint p y) (P.J (d.showPoint p y) a) =
      Q.J (F.map (d.showPoint p y)) (F.dv (d.showPoint p y) a)) ↔
    MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,M.Y.model) φ := by
  have h := d.fiber_chain c F p hφ he
  have hJ (y : L.Y.carrier) (v : L.Y.model) := c.complex_val p (he y) _ _ (h y v)
  constructor
  · intro hp y
    apply (complex_iff y (hφ y)).mpr
    intro v
    apply c.vf_injective p (φ y)
    apply Subtype.ext
    exact (h y (Complex.I • v)).symm.trans ((congrArg Subtype.val
      ((congrArg (F.dv (d.showPoint p y)) (d.vf_complex p y v)).trans
        (hp y _))).trans (hJ y v))
  · intro hf y a
    obtain ⟨v,rfl⟩ := d.vf_surjective p y a
    apply Subtype.ext
    rw [← d.vf_complex, h, hJ]
    exact congrArg (fun w => (c.vf p (φ y) w).val)
      ((complex_iff y (hφ y)).mp (hf y) v)

end Development
end NonlinearBKNMorphism.Graphs.Suspension
