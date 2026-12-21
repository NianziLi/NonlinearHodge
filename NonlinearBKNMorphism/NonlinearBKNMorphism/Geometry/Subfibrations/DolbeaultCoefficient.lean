import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexSubmersionChart
import NonlinearBKNMorphism.Geometry.Linearization.AdaptedProduct
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph

/-!
The contracted Dolbeault coefficient for an arbitrary holomorphic base
coordinate in an adapted product chart. Its germ is obtained from the
given quotient operator alone. No complementary connection is required.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [IsScalarTower ℝ ℂ W] {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

namespace Relative
open ChartedSpace

variable (D : QuotientDbar P)

def antiRepresentative (x : X) (b : B) : ComplexTangent B V x :=
  Classical.choose ((P.T01 x).mkQ_surjective (dbarLift P D x (baseBar b)))

theorem antiRepresentative_eq (x : X) (b : B) :
    (P.T01 x).mkQ (antiRepresentative D x b) = dbarLift P D x (baseBar b) :=
  Classical.choose_spec ((P.T01 x).mkQ_surjective (dbarLift P D x (baseBar b)))

omit [IsScalarTower ℝ ℂ W] in
/-- Evaluating on any antiholomorphic lift gives exactly the coefficient
of the original Dolbeault operator. -/
theorem read_anti {x : X} (g : X → W) (h : VerticalCR P g x)
    (v : RealT B V x) {b : B} (hb : bundleD (B := B) (V := V) P.f x v = b) :
    readCoord (fiberComponentD B V g x) (antiRepresentative D x b) =
      readCoord (fiberComponentD B V g x) (vec v ((dolbeaultJ P D).J x v)) := by
  obtain ⟨a,ha⟩ := (mem_antiPlane_iff P D x v _).mpr rfl
  have he : a.val = cMap (bundleD (B := B) (V := V) P.f x)
      (vec v ((dolbeaultJ P D).J x v)) := by
    rw [← dbarLift_right P D x a,ha]
    rfl
  have hbar : a = baseBar b := by
    apply Subtype.ext
    rw [he]
    exact vec_ext hb (((dolbeaultJ P D).base x v).trans (congrArg (Complex.I • ·) hb))
  subst a
  exact read_same _ (P.J x) (P.square x) _ h _ _ ((quotient_eq_iff _ _ _).mp
    ((antiRepresentative_eq D x b).trans ha))

private theorem smooth_anti {x : X} {a : X → B} {g : X → W}
    (hs : ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f x) (P.f y) (a y)) x)
    (hg : ContMDiffAt IX 𝓘(ℝ,W) ∞ g x)
    (hv : ∀ᶠ y in 𝓝 x, VerticalCR P g y) :
    ContMDiffAt IX 𝓘(ℝ,W) ∞ (fun y => readCoord (fiberComponentD B V g y)
      (antiRepresentative D y (a y))) x := by
  have h : SmoothBaseAt B V P.f (fun y => (baseBar (a y)).val) x := by
    refine ⟨P.f x,mem_chart_source _ _,hs,?_⟩
    have e : (fun y => inChartD ℂ (chartAt B (P.f x)) (P.f y) (vi (baseBar (a y)).val)) =
        fun y => Complex.I • chartVector ℂ B (P.f x) (P.f y) (a y) := by
      funext y
      change inChartD ℂ (chartAt B (P.f x)) (P.f y) (Complex.I • a y) = _
      rw [map_smul]
      rfl
    rw [e]
    let I : B →L[ℝ] B := (Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
    have di : ContMDiffAt IB IB ∞ I (chartVector ℂ B (P.f x) (P.f x) (a x)) :=
      contMDiffAt_iff_contDiffAt.mpr I.contDiff.contDiffAt
    exact di.comp x hs
  obtain ⟨L,⟨hr,hi⟩,hq⟩ := dbar_germ D (a := fun y => baseBar (a y)) h
  have d₁ := tangent_eval hg hr
  have d₂ := tangent_eval hg hi
  have scale {f : X → W} (d : ContMDiffAt IX 𝓘(ℝ,W) ∞ f x) (r : ℂ) :
      ContMDiffAt IX 𝓘(ℝ,W) ∞ (fun y => r • f y) x := by
    let R : W →L[ℝ] W := (r • ContinuousLinearMap.id ℂ W).restrictScalars ℝ
    have dR : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ R (f x) :=
      contMDiffAt_iff_contDiffAt.mpr R.contDiff.contDiffAt
    exact dR.comp x d
  apply (scale (d₁.add (scale d₂ Complex.I)) ((2 : ℂ)⁻¹)).congr_of_eventuallyEq
  filter_upwards [hq, hv] with y hy hy'
  exact read_same _ (P.J y) (P.square y) _ hy' _ (L y)
    ((quotient_eq_iff _ _ _).mp ((antiRepresentative_eq D _ _).trans hy.symm))


variable (C : ProductChart P W) (s : S)

/-- Return from the prescribed base chart and the fiber coordinate to X. -/
def decode (y : B × W) : X := C.c.symm (C.d ((chartAt B s).symm y.1), y.2)

def lifted (b : B) (x : X) : W :=
  readCoord (fiberComponentD B V C.g x)
    (antiRepresentative D x (baseD (chartAt B s).symm (chartAt B s (P.f x)) b))

def gamma (b : B) (y : B × W) : W := lifted D C s b (decode C s y)

omit [IsScalarTower ℝ ℂ W] in
theorem decode_eq {x : X} (hx : x ∈ C.c.source) (hb : P.f x ∈ (chartAt B s).source) :
    decode C s (chartAt B s (P.f x),C.g x) = x := by
  simp only [decode,(chartAt B s).left_inv hb,C.decode hx]

omit [IsScalarTower ℝ ℂ W] in
theorem gamma_apply {x : X} (hx : x ∈ C.c.source) (hb : P.f x ∈ (chartAt B s).source)
    (b : B) (v : RealT B V x)
    (hv : bundleD (B := B) (V := V) P.f x v = baseD (chartAt B s).symm (chartAt B s (P.f x)) b) :
    gamma D C s b (chartAt B s (P.f x),C.g x) =
      readCoord (fiberComponentD B V C.g x) (vec v ((dolbeaultJ P D).J x v)) := by
  simp only [gamma,decode_eq C s hx hb]
  exact read_anti D _ (C.cr x hx) v hv

local instance baseReal : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

theorem gamma_smooth {x : X} (hx : x ∈ C.c.source) (hb : P.f x ∈ (chartAt B s).source)
    (b : B) : ContDiffAt ℝ ∞ (gamma D C s b) (chartAt B s (P.f x),C.g x) := by
  let d := chartAt B s
  let y := (d (P.f x),C.g x)
  let a := fun z => baseD d.symm (d (P.f z)) b
  have hd : ContMDiffOn IB IB ∞ d d.source := contMDiffOn_chart
  have hi : ContMDiffOn IB IB ∞ d.symm d.target := contMDiffOn_chart_symm
  have ha : ContMDiffAt IX IB ∞ (fun z => chartVector ℂ B (P.f x) (P.f z) (a z)) x := by
    apply smooth_base_input (e := d.symm) (d := d) (hd.contMDiffAt (d.open_source.mem_nhds hb))
      (hi.contMDiffAt (d.open_target.mem_nhds (d.map_source hb))) _ _ b
    · exact (d.open_source.eventually_mem hb).mono fun _ hz => d.left_inv hz
    · exact (d.open_source.eventually_mem hb).mono fun _ hz =>
        (hi.contMDiffAt (d.open_target.mem_nhds (d.map_source hz))).mdifferentiableAt (by simp)
  have hc := smooth_anti D ha (C.fiberAt hx)
    ((C.c.open_source.eventually_mem hx).mono C.cr)
  have hf : ContMDiffAt 𝓘(ℝ,B × W) IB ∞ Prod.fst y :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hg : ContMDiffAt 𝓘(ℝ,B × W) 𝓘(ℝ,W) ∞ Prod.snd y :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have hh := (C.baseAt (C.over _ hx).1).comp_of_eq
    ((hi.contMDiffAt (d.open_target.mem_nhds (d.map_source hb))).comp y hf) (d.left_inv hb)
  have he : (C.d (d.symm y.1),y.2) = C.c x :=
    Prod.ext ((congrArg C.d (d.left_inv hb)).trans (C.over x hx).2.symm) rfl
  have hk : ContMDiffAt 𝓘(ℝ,B × W) IX ∞ (decode C s) y :=
    (C.invAt (C.c.map_source hx)).comp_of_eq (hh.prodMk_space hg) he
  exact contMDiffAt_iff_contDiffAt.mp (hc.comp_of_eq hk (decode_eq C s hx hb))

end Relative
end NonlinearBKNMorphism.Subfibrations
