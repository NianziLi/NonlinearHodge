import ComplexFiberBundle.Geometry.PeriodMaps.RealBar
import ComplexFiberBundle.Geometry.PeriodMaps.LocalRealPrimitive

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod

variable {n : ℕ}

open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- A smooth representative near each point, with holomorphic differences. -/
structure SmoothAtlas (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] where
  v : Y → Y → ℂ
  smooth : ∀ (x : Y), ∀ᶠ y in 𝓝 x, ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z = y →
    ContDiffAt ℝ ∞ (v x ∘ c.param) z
  agree : ∀ (x : Y), ∀ᶠ y in 𝓝 x, v y - v x ∈ oxCoeff (Coord n) Y y

namespace SmoothAtlas
variable (A : SmoothAtlas n Y)

def form : OneForm n Y := fun c z => realBar (A.v (c.param z) ∘ c.param) z

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem regular (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (A.v (c.param z) ∘ c.param) z :=
  (A.smooth _).self_of_nhds c z hz rfl

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem germ (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    A.form c =ᶠ[𝓝 z] realBar (A.v (c.param z) ∘ c.param) := by
  have h := (c.hol z hz).continuousAt
  filter_upwards [h.eventually (A.smooth _),h.eventually (A.agree _),c.openDom.eventually_mem hz]
    with y hy he hy'
  have h' : ∀ᶠ t in 𝓝 (c.param y),
      ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ⊤ (A.v (c.param y) - A.v (c.param z)) t := he
  have hd : DifferentiableAt ℂ
      (A.v (c.param y) ∘ c.param - A.v (c.param z) ∘ c.param) y :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((h'.self_of_nhds.mdifferentiableAt (by simp)).comp y (c.hol y hy'))
  have hh := realBar_zero hd
  rw [realBar_sub ((A.regular c hy').differentiableAt (by simp))
    ((hy c y hy' rfl).differentiableAt (by simp))] at hh
  exact sub_eq_zero.mp hh

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem form_smooth (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (A.form c) z :=
  (realBar_smooth (A.regular c hz)).congr_of_eventuallyEq (A.germ c hz)

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem covector : SmoothCovectorField A.form := by
  refine ⟨fun c _ _ hz => A.form_smooth c hz, ?_⟩
  intro c d _ _ z hz hd a
  have he : d.param (changeParam c d z) = c.param z := (readSpec d hd).2.1
  have h : DifferentiableAt ℂ (changeParam c d) z :=
    mdifferentiableAt_iff_differentiableAt.mp ((readSpec d hd).2.2.comp z (c.hol z hz))
  have heq : d.param ∘ changeParam c d =ᶠ[𝓝 z] c.param := by
    filter_upwards [(c.hol z hz).continuousAt.eventually (d.openImage.eventually_mem hd)] with y hy
    exact (readSpec d hy).2.1
  let g := A.v (c.param z)
  have hf : ContDiffAt ℝ ∞ (g ∘ d.param) (changeParam c d z) :=
    (A.smooth (c.param z)).self_of_nhds d _ (readSpec d hd).1 he
  have hl : (g ∘ d.param) ∘ changeParam c d =ᶠ[𝓝 z] g ∘ c.param :=
    heq.fun_comp g
  unfold form
  rw [he,← realBar_transport h (hf.differentiableAt (by simp))]
  rw [realBar_apply ((hf.differentiableAt (by simp)).comp z (h.restrictScalars ℝ)),
    realBar_apply ((A.regular c hz).differentiableAt (by simp)),hl.fderiv_eq]

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem form_type (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    localExterior (A.form c) z (Complex.I • a) (Complex.I • b) =
      localExterior (A.form c) z a b := by
  simp only [localExterior,(A.germ c hz).fderiv_eq]
  exact realBar_11 (A.regular c hz) a b

def correction (u : Y → ℝ) (hu : SmoothPotential (n := n) u) : SmoothAtlas n Y where
  v _ := liftI u
  smooth _ := Eventually.of_forall fun _ c z hz _ =>
    liftI_smooth (hu.2 c |>.contDiffAt (c.openDom.mem_nhds hz))
  agree _ := Eventually.of_forall fun y => by
    rw [sub_self]
    exact (oxCoeff _ _ y).zero_mem

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem correction_exterior {u : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (a b : Coord n) :
    localExterior ((correction u hu).form c) z a b = ddc u c z a b :=
  realBar_liftI ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)) a b

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem correction_smooth {u : Y → ℝ} (hu : SmoothPotential (n := n) u) :
    SmoothCovectorField (A.form - (correction u hu).form) := by
  refine ⟨fun c _ _ hz => (A.form_smooth c hz).sub ((correction u hu).form_smooth c hz),?_⟩
  intro c d h k z hz hd a
  simp only [Pi.sub_apply,sub_apply,A.covector.2 c d h k z hz hd a,
    (correction u hu).covector.2 c d h k z hz hd a]

variable [CompactSpace Y] [T2Space Y]

theorem decompose {om : Forms n Y} (ho : Kahler om) :
    ∃ (u : Y → ℝ) (_ : SmoothPotential (n := n) u) (b : Y → Y → ℝ),
      ∀ x, ∀ᶠ y in 𝓝 x, ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z = y →
        ContDiffAt ℝ ∞ (b x ∘ c.param) z ∧
        fderiv ℝ (b x ∘ c.param) z = A.form c z - realBar (liftI (u ∘ c.param)) z := by
  obtain ⟨u,hu,he⟩ := exactRealPotential ho A.covector A.form_type
  let B := correction u hu
  have hc (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (v w : Coord n) :
      localExterior ((A.form - B.form) c) z v w = 0 := by
    have e : localExterior (B.form c) z v w = localExterior (A.form c) z v w :=
      (correction_exterior hu c hz v w).trans (he c z hz v w)
    change localExterior (A.form c - B.form c) z v w = 0
    rw [localExterior,altJet_apply,fderiv_sub ((A.form_smooth c hz).differentiableAt (by simp))
      ((B.form_smooth c hz).differentiableAt (by simp))]
    simp only [sub_apply]
    rw [localExterior,localExterior,altJet_apply,altJet_apply] at e
    linarith
  choose b hb using local_real_primitive (A.correction_smooth hu) hc
  exact ⟨u,hu,b,hb⟩

end SmoothAtlas

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
