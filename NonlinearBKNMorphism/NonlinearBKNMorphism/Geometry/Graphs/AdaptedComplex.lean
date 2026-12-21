import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import NonlinearBKNMorphism.Geometry.Graphs.VerticalProjection

/-!
# Base-preserving complex coordinates

We keep the prescribed holomorphic base chart, complement its differential
using only complex coordinates in the total space, and apply the real
inverse function theorem. The resulting atlas both realizes the given
complex structure and supplies the adapted charts used for linearization.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs
open ComplexCoordinates

set_option maxHeartbeats 800000

universe u v v' w z z'
variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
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
  {I : TotalJ P} {K : TotalJ Q}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


/-- All coordinates are compatible with the total complex structure and
their first components are the preferred holomorphic coordinates of the
base. No inverse coordinates appear in the hypotheses on the projection. -/
structure BaseCover (I : TotalJ P) extends Cover I.endomorphism (B × V) where
  projects : ∀ x z, z ∈ (atPoint x).e.source →
    P.f z ∈ (chartAt B (P.f x)).source ∧
      ((atPoint x).e z).1 = chartAt B (P.f x) (P.f z)

omit [FiniteDimensional ℂ G] in
private theorem pair_cr {x z : X} (d : Chart I.endomorphism G) (p : G →L[ℂ] V)
    (hz : z ∈ d.e.source) (hs : P.f z ∈ (chartAt B (P.f x)).source) :
    ∀ v, realD (B × V) (B × V) (fun y => (chartAt B (P.f x) (P.f y), p (d.e y))) z
        (I.endomorphism z v) =
      Complex.I • realD (B × V) (B × V)
        (fun y => (chartAt B (P.f x) (P.f y), p (d.e y))) z v := by
  let _ := realBaseSmooth B S
  let a := chartAt B (P.f x)
  have ra : ContMDiffOn IB IB ∞ a a.source := contMDiffOn_chart
  have ha : MDifferentiableAt IB IB a (P.f z) :=
    (ra.contMDiffAt (a.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have ha' : MDifferentiableAt IC IC a (P.f z) :=
    (contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hs)).mdifferentiableAt one_ne_zero
  have df := (P.smooth z).mdifferentiableAt (by simp)
  have dd := (d.forward z hz).mdifferentiableAt one_ne_zero
  have hp : MDifferentiableAt 𝓘(ℝ,G) 𝓘(ℝ,V) p (d.e z) :=
    mdifferentiableAt_iff_differentiableAt.mpr (p.restrictScalars ℝ).differentiableAt
  let l := fun y => (a (P.f y), p (d.e y))
  have dl := (ha.comp z df).prodMk_space (hp.comp z dd)
  have el : realD (B × V) (B × V) l z =
      (realD (B × V) B (a ∘ P.f) z).prod (realD (B × V) V (p ∘ d.e) z) := by
    apply HasMFDerivAt.mfderiv
    exact ⟨dl.continuousAt,(ha.comp z df).hasMFDerivAt.2.prodMk (hp.comp z dd).hasMFDerivAt.2⟩
  intro v
  rw [el, realD_comp z ha df]
  apply Prod.ext
  · have he : realD (B × V) B P.f z (I.endomorphism z v) =
        Complex.I • realD (B × V) B P.f z v := I.base _ _
    have hh : ⇑(realD B B a (P.f z)) = ⇑(baseD a (P.f z)) :=
      funext fun b => (Linearization.Curved.base_deriv_real ha' ha b).symm
    change realD B B a (P.f z) (realD (B × V) B P.f z (I.endomorphism z v)) =
      Complex.I • realD B B a (P.f z) (realD (B × V) B P.f z v)
    rw [he,hh,map_smul]
  · change realD (B × V) V (p ∘ d.e) z (I.endomorphism z v) =
      Complex.I • realD (B × V) V (p ∘ d.e) z v
    rw [realD_proj p dd,realD_proj p dd,d.cr _ hz,map_smul]

/-- Adapt any complex atlas to the bundle projection. If the original
coordinates are smooth then the adapted atlas inherits that regularity. -/
theorem baseCover_exists (C : Cover I.endomorphism G) :
    ∃ A : BaseCover I, C.Smooth → A.toCover.Smooth := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := realBaseSmooth B S
  obtain ⟨H⟩ := horizontal_nonempty P
  have loc (x : X) : ∃ c : Chart I.endomorphism (B × V),
      x ∈ c.e.source ∧
      (∀ z ∈ c.e.source, P.f z ∈ (chartAt B (P.f x)).source ∧
        (c.e z).1 = chartAt B (P.f x) (P.f z)) ∧
      (C.Smooth → ContMDiffOn IX IX ∞ c.e c.e.source) := by
    let d := C.atPoint x
    let a := chartAt B (P.f x)
    have hx : x ∈ d.e.source := C.mem x
    have hs : P.f x ∈ a.source := mem_chart_source _ _
    let A := realD (B × V) B P.f x
    let D := realD (B × V) G d.e x
    have ha : Function.Surjective A := fun b => ⟨H.lift x b,H.base x b⟩
    have hJ (v : B × V) (hv : A v = 0) :
        ∃ w, A w = 0 ∧ D w = Complex.I • D v := by
      refine ⟨I.J x v,?_,d.cr _ hx v⟩
      exact (I.base x v).trans ((congrArg (Complex.I • ·) hv).trans (smul_zero _))
    obtain ⟨p,hp⟩ := verticalProjection A D ha (d.left hx).injective hJ
    let g := fun z => (a (P.f z),p (d.e z))
    have da : ContMDiffOn IB IB ∞ a a.source := contMDiffOn_chart
    have dp : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,V) ∞ p :=
      contMDiff_iff_contDiff.mpr (p.restrictScalars ℝ).contDiff
    have db := (da.contMDiffAt (a.open_source.mem_nhds hs)).comp x (P.smooth x)
    have de := ((dp _).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp x (d.forward x hx)
    have dg : ContMDiffAt IX IX 1 g x := (db.of_le (by simp)).prodMk_space de
    have hb : Function.Bijective (realD (B × V) (B × V) g x) := by
      have dl := db.mdifferentiableAt (by simp)
      have dr := de.mdifferentiableAt one_ne_zero
      have el : realD (B × V) (B × V) g x =
          (realD (B × V) B (a ∘ P.f) x).prod (realD (B × V) V (p ∘ d.e) x) := by
        apply HasMFDerivAt.mfderiv
        exact ⟨dg.continuousAt,dl.hasMFDerivAt.2.prodMk dr.hasMFDerivAt.2⟩
      have he : realD (B × V) B (a ∘ P.f) x = A := by
        unfold A realD mfderiv
        rw [ite_eq_left dl,ite_eq_left ((P.smooth x).mdifferentiableAt (by simp))]
        rfl
      have hfun : ⇑(realD (B × V) (B × V) g x) = fun v => (A v,p (D v)) := by
        funext v
        rw [el,he]
        exact Prod.ext rfl (realD_proj p ((d.forward _ hx).mdifferentiableAt one_ne_zero) v)
      rw [hfun]
      exact hp
    let U := d.e.source ∩ P.f ⁻¹' a.source
    have hU : U ∈ 𝓝 x := inter_mem (d.e.open_source.mem_nhds hx)
      ((P.smooth x).continuousAt.preimage_mem_nhds (a.open_source.mem_nhds hs))
    have hcr : ∀ᶠ z in 𝓝 x, ∀ v, realD (B × V) (B × V) g z (I.endomorphism z v) =
        Complex.I • realD (B × V) (B × V) g z v := by
      filter_upwards [hU] with z hz using pair_cr (x := x) d p hz.1 hz.2
    obtain ⟨c,hc,he⟩ := local_chart hU dg hb hcr
    refine ⟨c,hc,fun z hz => ⟨(he z hz).1.2,congrArg Prod.fst (he z hz).2⟩,?_⟩
    intro hC
    refine ContMDiffOn.congr ?_ (fun z hz => (he z hz).2)
    exact (da.comp P.smooth.contMDiffOn (fun z hz => (he z hz).1.2)).prodMk_space
      (dp.comp_contMDiffOn ((hC x).mono fun z hz => (he z hz).1.1))
  choose c hc projects sm using loc
  exact ⟨⟨⟨c,hc⟩,projects⟩,fun hC x => sm x hC⟩


namespace BaseCover

variable (C : BaseCover I) (hC : C.toCover.Smooth)

omit [IsScalarTower ℝ ℂ V] in
/-- The second component of a total complex coordinate is holomorphic
in the vertical directions of the original fiber bundle. -/
theorem vertical (x z : X) (hz : z ∈ (C.atPoint x).e.source)
    (k : verticalSpace B V P.f z) :
    fiberD (C.atPoint x).e z (P.J z k).val =
      Complex.I • fiberD (C.atPoint x).e z k.val := by
  let c := C.atPoint x
  let q := ContinuousLinearMap.snd ℝ B V
  have hq : MDifferentiableAt IX 𝓘(ℝ,V) q (c.e z) :=
    mdifferentiableAt_iff_differentiableAt.mpr q.differentiableAt
  have he := realD_comp z hq ((c.forward _ hz).mdifferentiableAt one_ne_zero)
  rw [realD_model,q.hasFDerivAt.fderiv] at he
  change realD (B × V) V (q ∘ c.e) z (P.J z k).val =
      Complex.I • realD (B × V) V (q ∘ c.e) z k.val
  rw [he,← I.vertical]
  exact congrArg Prod.snd (c.cr z hz k.val)

/-- The same coordinates serve as adapted charts for the relative
calculus, without choosing a second atlas. -/
def adapted (hC : C.toCover.Smooth) (x : X) : Adapted (B := B) (V := V) P.f P.J :=
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := complexBaseSmooth B S
  { total := (C.atPoint x).e
    base := chartAt B (P.f x)
    total_smooth := hC x
    total_inverse := (C.atPoint x).smooth_symm (hC x)
    base_holomorphic := contMDiffOn_chart
    base_inverse := contMDiffOn_chart_symm
    base_regular := fun _ ht => base_regular ht
    lies_over := fun z hz => (C.projects x z hz).1
    projection := fun z hz => (C.projects x z hz).2
    fiber_holomorphic := C.vertical x }

omit [IsScalarTower ℝ ℂ V] in
include hC in
theorem adapted_at (x : X) : ∃ c : Adapted (B := B) (V := V) P.f P.J, x ∈ c.total.source :=
  ⟨C.adapted hC x, C.mem x⟩

end BaseCover

/-- No adapted chart is required as input to the pullback constructions
when a real-smooth complex atlas realizing the total structure is given. -/
theorem adapted_of_cover (C : Cover I.endomorphism G) (hC : C.Smooth) (x : X) :
    ∃ c : Adapted (B := B) (V := V) P.f P.J, x ∈ c.total.source := by
  obtain ⟨A,hA⟩ := baseCover_exists C
  exact A.adapted_at (hA hC) x

end NonlinearBKNMorphism.Graphs
