import ComplexFiberBundle.Geometry.PeriodMaps.RealBarAssembly
import ComplexFiberBundle.Geometry.PeriodMaps.ChartRegularityTransfer
import ComplexFiberBundle.Geometry.PeriodMaps.RealClassInjective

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

variable {A : SmoothAtlas n Y} {u : Y → ℝ} {b : Y → Y → ℝ}

/-- The atlas of local real primitives obtained after subtracting
the global dᶜ-correction. -/
def Corrects (A : SmoothAtlas n Y) (u : Y → ℝ) (b : Y → Y → ℝ) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z = y →
    ContDiffAt ℝ ∞ (b x ∘ c.param) z ∧
    fderiv ℝ (b x ∘ c.param) z = A.form c z - realBar (liftI (u ∘ c.param)) z

def realAtlas (hb : Corrects A u b) : Code (realCoeff Y) ⊤ where
  rep := b
  lift x _ := by
    refine ⟨b x,?_⟩
    filter_upwards [(hb x).eventually_nhds] with y hy
    refine ⟨(b y - b x) y, locally_constant_of_zero (n := n) ?_⟩
    filter_upwards [hy,hb y] with t hx ht
    intro c z hz he
    obtain ⟨hu,hu'⟩ := hx c z hz he
    obtain ⟨hv,hv'⟩ := ht c z hz he
    refine ⟨hv.sub hu,?_⟩
    change fderiv ℝ ((b y ∘ c.param) - (b x ∘ c.param)) z = 0
    rw [fderiv_sub (hv.differentiableAt (by simp)) (hu.differentiableAt (by simp)),hv',hu',sub_self]

theorem hol_correction (hu : SmoothPotential (n := n) u) (hb : Corrects A u b) (x : Y) :
    A.v x - liftI u - (fun t => (b x t : ℂ)) ∈ oxCoeff (Coord n) Y x := by
  apply (oxCoeff_iff _ _ _).mpr
  let _ : IsManifold 𝓘(ℂ, Coord n) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  apply RelativeCurve.germ_of_mdiff
  filter_upwards [A.smooth x,A.agree x,hb x] with y hy hy' h
  apply mdiff_of_patches
  intro c z hz he
  have hd : ∀ᶠ t in 𝓝 y,
      ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ⊤ (A.v y - A.v x) t := hy'
  have hol : DifferentiableAt ℂ (A.v y ∘ c.param - A.v x ∘ c.param) z :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((hd.self_of_nhds.mdifferentiableAt (by simp)).comp_of_eq z (c.hol z hz) he)
  have hv := hy c z hz he
  have h' := (A.smooth y).self_of_nhds c z hz he
  have eq := realBar_zero hol
  rw [realBar_sub (h'.differentiableAt (by simp)) (hv.differentiableAt (by simp))] at eq
  obtain ⟨hr,hr'⟩ := h c z hz he
  apply corrected hv ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)) hr
  rw [hr',SmoothAtlas.form,he,sub_eq_zero.mp eq]

variable [CompactSpace Y] [T2Space Y]

theorem atlas_of_class (p : Code (oxCoeff (Coord n) Y) ⊤) :
    ∃ (A : SmoothAtlas n Y) (g : Y → ℂ),
      ∀ x, p.rep x - g - A.v x ∈ oxCoeff (Coord n) Y x := by
  obtain ⟨g,hg⟩ := smooth_split p
  choose v hv hv' using hg
  let a : SmoothAtlas n Y :=
    { v := v
      smooth := fun x => (hv x).mono fun _ ht => smooth_on_patches ht
      agree := by
        intro x
        filter_upwards [hv' x] with y hy
        have h := (oxCoeff (Coord n) Y y).sub_mem hy (hv' y).self_of_nhds
        rwa [sub_sub_sub_cancel_left] at h }
  exact ⟨a,g,fun x => (hv' x).self_of_nhds⟩

theorem real_lift {om : Forms n Y} (ho : Kahler om) (p : Code (oxCoeff (Coord n) Y) ⊤) :
    ∃ q : Code (realCoeff Y) ⊤, (realToOx (Coord n) Y).mapHOne ⊤ (clQ q) = clQ p := by
  obtain ⟨A,g,hg⟩ := atlas_of_class p
  obtain ⟨u,hu,b,hb⟩ := A.decompose ho
  let q := realAtlas (show Corrects A u b from hb)
  refine ⟨q,(eq_classes ((realToOx (Coord n) Y).mapCode q) p).mpr ⟨g + liftI u,?_⟩⟩
  intro x _
  change p.rep x - (fun t => (b x t : ℂ)) - (g + liftI u) ∈ oxCoeff (Coord n) Y x
  have h := (oxCoeff (Coord n) Y x).add_mem (hg x) (hol_correction hu (A := A) (b := b) hb x)
  convert h using 1
  abel

/-- First cohomology of the real constant sheaf maps bijectively to
first cohomology of O on every compact Kähler manifold. -/
theorem realPeriodComparison {om : Forms n Y} (ho : Kahler om) :
    Function.Bijective ((realToOx (Coord n) Y).mapHOne ⊤) := by
  refine ⟨realToOx_injective _ _, ?_⟩
  intro t
  refine Quot.inductionOn t ?_
  intro p
  obtain ⟨q,hq⟩ := real_lift ho p
  exact ⟨clQ q,hq⟩

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
